import Lake
open Lake DSL

package AnchoredRing

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "c44e0c8ee63ca166450922a373c7409c5d26b00b"

lean_lib AnchoredRing
lean_lib IndexedRing

@[default_target]
lean_lib Check
