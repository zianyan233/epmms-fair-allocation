#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export OPENBLAS_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
build_dir=$(mktemp -d "$PWD/.build.XXXXXXXX")
trap 'rm -rf -- "$build_dir"' EXIT
cxx=${CXX:-g++}
"$cxx" -O2 -std=c++17 -Wall -Wextra -pedantic finite_search.cpp -o "$build_dir/finite_search"
"$cxx" -O2 -std=c++17 -Wall -Wextra -pedantic verify_instances.cpp -o "$build_dir/verify_instances"
python3 check_algorithm.py
python3 check_published_bound.py
"$build_dir/finite_search"
"$build_dir/verify_instances"
