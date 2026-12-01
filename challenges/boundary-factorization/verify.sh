#!/usr/bin/env bash
set -euo pipefail

challenge_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
library_dir="$(cd -- "$challenge_dir/../.." && pwd)"
staging="$(mktemp -d)"
trap 'rm -rf -- "$staging"' EXIT

# Keep the module name identical on both sides, including its private constants.
mkdir -p "$staging/problem" "$staging/answer/Solution"
cp "$challenge_dir/BoundaryFactorization.lean" "$staging/problem/BoundaryFactorization.lean"
cp "$challenge_dir/Solution/BoundaryFactorization.lean" "$staging/answer/BoundaryFactorization.lean"
cp "$challenge_dir/Solution/Suppliers.lean" "$staging/answer/Solution/Suppliers.lean"

cd -- "$library_dir"
lake build ClusterFactorization >&2
lake env bash -s -- "$staging" <<'LEAN_BUILD'
set -euo pipefail
staging="$1"
# Include the trusted declarations that Comparator also checks against both exports.
targets=(
  BoundaryFactorizationChallenge.exists_word_realizing
  propext Quot.sound Classical.choice Quot Quot.mk Quot.lift Quot.ind
  String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
  optParam autoParam semiOutParam outParam
  Nat.zero Nat.succ Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd
  Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
)
for side in problem answer; do
  (
    module_root="$staging/$side"
    export LEAN_PATH="$module_root:${LEAN_PATH:-}"
    if [[ "$side" == answer ]]; then
      lean --root="$module_root" -o "$module_root/Solution/Suppliers.olean" \
        "$module_root/Solution/Suppliers.lean" >&2
    fi
    lean --root="$module_root" -o "$module_root/BoundaryFactorization.olean" \
      "$module_root/BoundaryFactorization.lean" >&2
    leanexport BoundaryFactorization -- "${targets[@]}" > "$staging/$side.ndjson"
  )
done
LEAN_BUILD

lake comparator --config "$challenge_dir/comparator.json" \
  --challenge-from-export "$staging/problem.ndjson" \
  --solution-from-export "$staging/answer.ndjson" --json
