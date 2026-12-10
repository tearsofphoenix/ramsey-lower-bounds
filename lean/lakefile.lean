import Lake
open Lake DSL

package «ramsey417» where

-- `precompileModules` makes `native_decide` run the checker as compiled C
-- instead of in the IR interpreter.
@[default_target]
lean_lib Ramsey417 where
  precompileModules := true
