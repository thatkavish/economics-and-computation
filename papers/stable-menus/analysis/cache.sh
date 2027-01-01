#!/bin/sh
# Download just the pinned Mathlib modules needed here, with their dependencies.
set -eu
cd "$(dirname "$0")"
lake exe cache get $(awk '/^public import Mathlib\./{print $3}' RealChallenge.lean StableMenus/*.lean | sort -u)
