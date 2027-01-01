#!/bin/sh
# Only the pinned Mathlib modules and their transitive dependencies.
set -eu
cd "$(dirname "$0")"
lake exe cache get $(awk '/^(public )?import Mathlib\./{print $NF}' RealChallenge.lean Sharp/*.lean Sharp.lean | sort -u)
