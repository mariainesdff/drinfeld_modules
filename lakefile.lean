import Lake
open Lake DSL

package «drinfeld_modules» {
  -- add any package configuration options here
}

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git"

@[default_target]
lean_lib «DrinfeldModules» {
  -- add any library configuration options here
}
