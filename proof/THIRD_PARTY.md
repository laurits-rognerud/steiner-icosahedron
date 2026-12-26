# Dependencies

The toolchain is Lean v4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc.
The manifest pins Mathlib v4.35.0 at 56a005855ea17e0b0958f73ec801ae140b0a1679.

The three files in Isoperimetric/ come from [Jonathan Ho's isoperimetric development](https://github.com/hojonathanho/isoperimetric/tree/29768f8beeaf17295cdf3853d37da35d7e2b0a5f).
The directory includes its Apache 2.0 license. All three files now use Lean modules and public imports. The proofs in Basic.lean and BrunnMinkowski.lean match the upstream sources.
PrekopaLeindler.lean is marked as modified for Lean 4.35.0. The port uses an almost-everywhere restriction on the measurable interval, the measure-preserving equivalence integral lemma, current case tags, Measurable.fun_comp, updated set notation lemmas and Measurable.of_eval. The statements are unchanged.
The imported Brunn–Minkowski theorem is compiled from these sources. It is included in the axiom audit.

SteinerPilot/ is the two-dimensional polygon proof from the preceding pilot, provided here so the present development builds without a separate project. The three-dimensional code uses the clean polygon implementation. The proof uses no external API calls.
