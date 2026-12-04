#!/usr/bin/env bash
# Forward to the shared Lake cache setup utility.
set -euo pipefail

repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
utility="$repo_root/submodules/aiq-lean-formalization-tools/scripts/setup-lake-cache.sh"
if [[ ! -f "$utility" ]]; then
  printf 'Lake cache setup utility is unavailable. Initialize submodules/aiq-lean-formalization-tools first.\n' >&2
  exit 1
fi
exec bash "$utility" "$@"
