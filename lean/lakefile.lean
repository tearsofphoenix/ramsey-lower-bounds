import Lake
open Lake DSL

package «ramsey_lean» where

-- `precompileModules` makes `native_decide` run the checker as compiled C
-- instead of in the IR interpreter.
@[default_target]
lean_lib RamseyLean where
  precompileModules := true
