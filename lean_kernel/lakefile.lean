import Lake
open Lake DSL

package «TspPhase3» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib «TspPhase3» where
  roots := #[`TspPhase3]
