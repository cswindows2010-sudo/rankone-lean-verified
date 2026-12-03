#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p verification
run_dir=$(mktemp -d verification/run.XXXXXXXX)
printf '%s\n' "$run_dir" > verification/latest
{
  git rev-parse HEAD 2>/dev/null || true
  lean --version
  lake --version
} | tee "$run_dir/environment.log"

if lake build 2>&1 | tee "$run_dir/lake-build.log"; then
  printf '0\n' > "$run_dir/lake-build.exit"
else
  status=$?
  printf '%s\n' "$status" > "$run_dir/lake-build.exit"
  printf '%s\n' "$status" > "$run_dir/verification.exit"
  exit "$status"
fi

# Import the compiled declarations into a new Lean process and ask the kernel for dependencies.
python3 - "$run_dir" <<'PY'
from pathlib import Path
import re
import sys

out = Path(sys.argv[1])
files = sorted(Path("RankOne").glob("*.lean"))
imports = ["import " + ".".join(p.with_suffix("").parts) for p in files]
names = []
for p in [Path("RankOne.lean"), *files]:
    scopes = []
    for line in p.read_text(encoding="utf-8-sig").splitlines():
        line = line.strip()
        ns = re.fullmatch(r"namespace\s+([\w.]+)", line)
        cmd = re.fullmatch(r"#print\s+axioms\s+(\S+)", line)
        if ns:
            scopes.append(ns[1])
        elif re.fullmatch(r"(?:noncomputable\s+)?section(?:\s+\w+)?", line):
            scopes.append("")
        elif re.fullmatch(r"end(?:\s+[\w.]+)?", line) and scopes:
            scopes.pop()
        elif cmd:
            name = cmd[1]
            if not name.startswith("RankOne."):
                name = ".".join([s for s in scopes if s] + [name])
            names.append(name)
if not names or len(set(names)) != len(names):
    sys.exit("Missing or duplicate theorem names in the source audit.")
(out/"expected.txt").write_text("\n".join(names)+"\n", encoding="utf-8")
(out/"Axioms.lean").write_text(
    "\n".join(imports + ["#print axioms " + name for name in names])+"\n", encoding="utf-8"
)
PY

if lake env lean "$run_dir/Axioms.lean" 2>&1 | tee "$run_dir/axioms.log"; then
  audit_status=0
else
  audit_status=$?
fi
if (( audit_status == 0 )); then
  python3 - "$run_dir" <<'PY' || audit_status=$?
from pathlib import Path
import re
import sys

p = Path(sys.argv[1])
expected = set((p/"expected.txt").read_text(encoding="utf-8").splitlines())
output = (p/"axioms.log").read_text(encoding="utf-8")
pattern = r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
allowed = {"propext", "Classical.choice", "Quot.sound"}
found = set()
for name, dependencies in re.findall(pattern, output):
    used = {dep.strip() for dep in dependencies.split(",") if dep.strip()}
    if used - allowed:
        sys.exit(f"{name} uses {sorted(used - allowed)}")
    found.add(name)
if found != expected:
    sys.exit(f"Axiom output differs for {sorted(found ^ expected)}")
print(f"Checked {len(found)} theorem axiom results.")
PY
fi
printf '%s\n' "$audit_status" > "$run_dir/verification.exit"
exit "$audit_status"
