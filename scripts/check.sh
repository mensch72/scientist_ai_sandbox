#!/usr/bin/env bash
# Full check of the Tier 0 pilot.  Run from the repository root.
#
#  1. No `sorry`, `admit`, `native_decide`, `#eval!` or new `axiom` anywhere in the sources.
#  2. No `noncomputable` in the files that contain the constructions.
#  3. `lake build`, which also runs the demos (`Tier0/Demo.lean`) and the build-time checks in
#     `Tier0/Check.lean`: every listed construction is compiled, and every declaration of the
#     project depends only on the axioms propext, Classical.choice and Quot.sound.
set -euo pipefail
cd "$(dirname "$0")/.."

fail=0

# Strip comments and doc strings before searching, so that prose may mention these words.
strip() {
  python3 - "$1" <<'PY'
import re, sys
s = open(sys.argv[1]).read()
s = re.sub(r'/-.*?-/', '', s, flags=re.S)   # block comments and doc strings
s = re.sub(r'--.*', '', s)                  # line comments
sys.stdout.write(s)
PY
}

for f in Tier0.lean Tier0/*.lean; do
  body="$(strip "$f")"
  for word in 'sorry' 'admit' 'native_decide' '#eval!' ; do
    if grep -qF -- "$word" <<<"$body"; then
      echo "FAIL: '$word' occurs in $f"; fail=1
    fi
  done
  if grep -qE '^\s*axiom\b' <<<"$body"; then
    echo "FAIL: an axiom is declared in $f"; fail=1
  fi
done

# Files that hold the constructions (trainers, update steps, initial distributions, predictors).
for f in Tier0/FinDist.lean Tier0/Trainer.lean Tier0/BaseTrainer.lean Tier0/SampleTrainer.lean \
         Tier0/Counterexample.lean Tier0/TwoTrainer.lean Tier0/TwoFullGroup.lean \
         Tier0/SGD.lean Tier0/Scalable.lean Tier0/Close.lean Tier0/Approx.lean \
         Tier0/Deployment.lean Tier0/Bits.lean Tier0/SCM.lean \
         Tier0/MeanField.lean Tier0/Convergence.lean Tier0/DataSGD.lean \
         Tier0/DataExamples.lean Tier0/DataGroup.lean Tier0/Ratio.lean \
         Tier0/DataGroupBase.lean Tier0/Coupling.lean Tier0/CoupledRuns.lean \
         Tier0/CoupledSGD.lean ; do
  if grep -qw 'noncomputable' <<<"$(strip "$f")"; then
    echo "FAIL: 'noncomputable' occurs in construction file $f"; fail=1
  fi
done

if [ "$fail" -ne 0 ]; then exit 1; fi
echo "source checks passed"

lake build
echo "all checks passed"
