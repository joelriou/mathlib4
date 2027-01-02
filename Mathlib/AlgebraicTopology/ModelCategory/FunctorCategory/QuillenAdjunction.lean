/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.FunctorCategory.Projective
public import Mathlib.AlgebraicTopology.ModelCategory.QuillenAdjunction

/-!
# `colimConstAdj` is a Quillen adjunction

Let `J` be a category and `C` be a model category. Assume that colimits of
shape `J` exist in `C` and that the projective model structre on `J ⥤ C` exists.
In this file, we show that the adunction `colimConstAdj : colim ⊣ Functor.const J`
between the categories `J ⥤ C` and `C` is a Quillen adjunction.

-/

public section

open CategoryTheory Limits

namespace HomotopicalAlgebra.FunctorCategory.projectiveModelStructure

variable {J C : Type*} [Category* J] [Category* C]
  [ModelCategory C] [HasProjectiveModelStructure J C]

instance : (Functor.const (C := C) J).PreservesFibrations where
  fibrations_le_inverseImage _ _ f hf := by
    simp only [← HomotopicalAlgebra.fibration_iff, MorphismProperty.inverseImage_iff,
      fibration_iff, Functor.const_map_app] at hf ⊢
    infer_instance

instance : (Functor.const (C := C) J).PreservesWeakEquivalences where
  weakEquivalences_le_inverseImage _ _ f hf := by
    simp only [← HomotopicalAlgebra.weakEquivalence_iff, MorphismProperty.inverseImage_iff,
      weakEquivalence_iff, Functor.const_obj_obj, Functor.const_map_app] at hf ⊢
    infer_instance

variable [HasColimitsOfShape J C]

instance : (colimConstAdj (J := J) (C := C)).IsQuillen where
  preservesCofibrations := by
    rw [← (colimConstAdj (J := J) (C := C)).preservesTrivialFibrations_iff]
    infer_instance

instance : (colim (J := J) (C := C)).PreservesCofibrations :=
  colimConstAdj.preservesCofibrations

instance : (colim (J := J) (C := C)).PreservesTrivialCofibrations :=
  colimConstAdj.preservesTrivialCofibrations

end HomotopicalAlgebra.FunctorCategory.projectiveModelStructure
