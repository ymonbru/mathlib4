/-
Copyright (c) 2026 Yannis Monbru-Carcelero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannis Monbru Carcelero
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits
public import Mathlib.Topology.Sheaves.KPresheaf

/-!
# K-sheaves

We define K-sheaves on `X` a T2 topological space with value in an arbitrary category `A`.

This coresponds to the presheaves `F : KPresheaf A X` such that:

* `F.obj (∅)` is terminal.
* For any two compacts subsets `K₁` and `K₂` of `X`, `F.obj (K₁ ∪ K₂)` is the pullback
  of `F.obj K₁` and `F.obj K₂` over `F.obj (K₁ ∩ K₂)`.
* For any compact subset `K` of `X`, `F.obj K` is the colimit of the `F.obj L` for all the compacts
  subsets `L` of `X` such that `K` is in the interior of `L`.

The category of K-sheaves is a topos, because it is equivalent to the category of sheaves over `X`
(TODO Yannis Monbru Carcelero), but the condition that `K`-presheaves need to verify to
be `K`-sheaves is _not_ expressed as the sheaf condition for a Grothendieck topology on
compact sets. Indeed, two of three conditions do involve limits, but the third
`nonempty_isColimit_coconeOfCompact` involves colimits.

## References

*[J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli
spaces of pseudo-holomorphic curves*, Section A.1][Pardon2016]
*[Jacob Lurie, _Higher Topos Theory_, Section 1.1.5][LurieHTT]
-/

@[expose] public section

universe w v u

open Topology CategoryTheory TopologicalSpace Opposite Limits

variable {A : Type u} [Category.{v} A] {X : TopCat.{w}} [T2Space X]

namespace TopCat

/-- The K-sheaf condition. It's a generalisation of the one of J.Pardon (definition A.1.4) that
  correspond to the one of J.Lurie (definition 7.3.4.1) in the case of usual categories.
-/
structure KPresheaf.IsKSheaf (P : KPresheaf A X) : Prop where
  nonempty_isTerminal : Nonempty (IsTerminal (P.obj (op ⊥)))
  isPullback {K₁ K₂ K₃ K₄ : Compacts X} (h : Lattice.BicartSq K₁ K₂ K₃ K₄) :
    IsPullback (P.map <| opHomOfLE h.le₂₄) (P.map <| opHomOfLE h.le₃₄)
      (P.map <| opHomOfLE h.le₁₂) (P.map <| opHomOfLE h.le₁₃)
  nonempty_isColimit_coconeOfCompacts (K : Compacts X) :
      Nonempty (IsColimit (P.coconeOfCompacts K))

variable (A X) in
/-- The object property of being a K-sheaf -/
abbrev KPresheaf.isKSheaf : ObjectProperty (KPresheaf A X) := IsKSheaf

variable (A X) in
/-- The category of K-sheaves taking values in `A` on a T2-Space. -/
abbrev KSheaf := (KPresheaf.isKSheaf A X).FullSubcategory

instance : (KPresheaf.isKSheaf A X).IsClosedUnderIsomorphisms where
  of_iso e h :=
    { nonempty_isTerminal := ⟨h.nonempty_isTerminal.some.ofIso (e.app _)⟩
      isPullback sq :=
        (h.isPullback sq).of_iso (e.app _) (e.app _) (e.app _) (e.app _)
          (by cat_disch) (by cat_disch) (by cat_disch) (by cat_disch)
      nonempty_isColimit_coconeOfCompacts K :=
        ⟨(IsColimit.equivOfNatIsoOfIso (Functor.isoWhiskerLeft _ e) _ _
            (by exact Cocone.ext (e.app _)))
          (h.nonempty_isColimit_coconeOfCompacts K).some⟩ }

variable {J K : Type*} [Category J] [Category K]
variable {C : Type*} [Category* C]
variable {F : J ⥤ K ⥤ C} (D : DiagramOfCones F) (Df : DiagramOfCones F.flip)

variable (Q : ∀ j, IsLimit (D.obj j)) (c : Cone D.conePoints) (hc : IsLimit c)
variable (Qf : ∀ k, IsLimit (Df.obj k)) (cf : Cone Df.conePoints) (hcf : IsLimit cf)

instance : Functor.Final <| CategoryTheory.Prod.swap J K:= by
  infer_instance


@[implicit_reducible, simps]
def bidule : Cone (Functor.uncurry.obj F) where
  pt := c.pt
  π.app x := (c.π.app x.1) ≫ (D.obj x.1).π.app x.2
  π.naturality {x y} f := by
    rw [← (D.obj y.1).w f.2,← c.w f.1]
    suffices (D.conePoints.map f.1) ≫ (D.obj y.1).π.app x.2 =
        (D.obj x.1).π.app x.2 ≫ (F.map f.1).app x.2 by
      dsimp
      slice_rhs 2 3 => rw [← this]
      simp only [Category.id_comp, Category.assoc]
      rfl
    simp only [DiagramOfCones.conePoints_obj, DiagramOfCones.conePoints_map, ConeMorphism.w,
      Cone.postcompose_obj_pt, Cone.postcompose_obj_π, NatTrans.comp_app, Functor.const_obj_obj]


def uncurryBiduleEqId : c ≅ coneOfConeUncurry Q (bidule D c) := by
    refine Cone.ext (Iso.refl _)  ?_
    intro j
    let s : Cone (F.obj j) :=
      { pt := c.pt, π := { app := fun k ↦ c.π.app j ≫ (D.obj j).π.app k} }
    suffices c.π.app j = (Q j).lift s by
      aesop
    apply  (Q j).uniq (s := s)
    aesop

def biduleIsLimit : IsLimit (bidule D c) := by
  apply IsLimit.ofConeOfConeUncurry Q
  exact hc.ofIsoLimit (uncurryBiduleEqId _ _ _)


noncomputable def truc : c.pt ≅ cf.pt := by
  have : Functor.uncurry.obj F ≅  CategoryTheory.Prod.swap _ _⋙ Functor.uncurry.obj F.flip :=
    eqToIso <| CategoryTheory.Functor.ext (by simp) (by simp)

  let h' := biduleIsLimit D Q c hc
  let hf' := biduleIsLimit Df Qf cf hcf

  exact IsLimit.conePointsIsoOfNatIso
    h' (IsLimit.ofPreservesConeTerminal
        (Functor.Initial.conesEquiv _ _).symm.functor
        hf') this

variable (Fj : J ⥤ C) (Fk : K ⥤ C) (c : Cone Fj) (cf : Cone Fk) (hcf : IsLimit cf) (isoJ : Fj ≅ D.conePoints) (isoK : Fk ≅ Df.conePoints)

variable (F) in
def uFIsoUFflip : Functor.uncurry.obj F ≅  CategoryTheory.Prod.swap _ _⋙ Functor.uncurry.obj F.flip :=
    eqToIso <| CategoryTheory.Functor.ext (by simp) (by simp)

noncomputable def youpi (compat : (Cone.postcompose (uFIsoUFflip F).hom).obj (bidule D ((Cone.postcompose isoJ.hom).obj c)) ≅
  Cone.whisker (CategoryTheory.Prod.swap J K) (bidule Df ((Cone.postcompose isoK.hom).obj cf))) : IsLimit c := by
  let c' := (Cone.postcomposeEquivalence isoJ).functor.obj c
  have iso : c ≅ (Cone.postcomposeEquivalence isoJ).inverse.obj c' := by
    refine Cone.ext (Iso.refl _) ?_
    intro j
    simp [c']
  suffices IsLimit c' by
    apply IsLimit.ofIsoLimit _ iso.symm
    apply IsLimit.ofPreservesConeTerminal _ this

  suffices IsLimit (bidule D c') by
    apply IsLimit.ofIsoLimit _ (uncurryBiduleEqId _ Q _).symm
    apply coneOfConeUncurryIsLimit _ this

  apply (IsLimit.equivOfNatIsoOfIso (uFIsoUFflip F) _ _ _).invFun

  · let cf' := (Cone.postcomposeEquivalence isoK).functor.obj cf

    let hf' := biduleIsLimit Df Qf cf' (by
    exact IsLimit.ofPreservesConeTerminal _ hcf)


    apply (IsLimit.ofPreservesConeTerminal (Functor.Initial.conesEquiv _ _).symm.functor  hf')

  · exact compat


instance [HasLimitsOfSize.{w, w} A] [HasLimitsOfSize.{0, 0} A] : (KPresheaf.isKSheaf A X).IsClosedUnderFiniteLimits where
  isClosedUnderLimitsOfShape J _ _ :=
    {
      limitsOfShape_le := by
        intro F ⟨⟨diag,π,isLimit⟩ ,h⟩
        exact {
          nonempty_isTerminal := by
            apply Nonempty.intro
            let D : DiagramOfCones <| (Functor.const J).obj (Functor.empty A) :=
              {
                obj j := asEmptyCone <| (diag.obj j).obj (op ⊥ )
                map {j j'} f:= {
                  hom := IsTerminal.from (h j').nonempty_isTerminal.some _
                  }
              }

            let Df : DiagramOfCones <| ((Functor.const J).obj (Functor.empty A)).flip :=
              {
                obj k := PEmpty.elim k.as
                map {k k'} f:= PEmpty.elim k.as
              }

            let Q (j : J) := (h j).nonempty_isTerminal.some

            let c : Cone D.conePoints := {-- ça est-ce que on ne voudrait pas juste calcule ponctuellement la limite de diag?
              pt := F.obj (op ⊥)
              π.app j := by
                apply (Q j).from
            }


            apply youpi Df D (fun k ↦ PEmpty.elim k.as) Q _ D.conePoints _ c

            · --limite des préfaisceaux calculés ponctuellement
              sorry
            · refine Cone.ext ?_ ?_
              · exact Iso.refl _
              · intro j
                exact PEmpty.elim j.1.as
            · exact (Functor.empty A).emptyExt Df.conePoints
            · exact Iso.refl _

          isPullback {K₁ _ _ _} sq := by
            constructor
            · apply Nonempty.intro

              let F := cospan (diag.flip.map <| (opHomOfLE sq.le₁₂)) (diag.flip.map <| (opHomOfLE sq.le₁₃))

              let D : DiagramOfCones F :=
              {
                obj w := match w with
                  |.one => by
                    --ça c'est des calculs ponctuels de limites de préfaisceaux
                    sorry
                  |.left => sorry
                  |.right => sorry
                map := sorry
              }

              let Df : DiagramOfCones F.flip :=
              {
                obj j := by
                  simp [F]



                  exact {
                    pt := (diag.obj j).obj (op K₁)
                    π.app x:= by
                      simp
                      sorry
                  }
                map := sorry
              }

              refine youpi D Df ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · --toujours le truc des calculs de préfaisceaux
                sorry
              · intro k
                dsimp [Df]
                --exact ((h k).isPullback sq).isLimit'.some
                -- ça sera bon quand la def de Df sera bonne

                sorry
              · exact diag.flip.obj (op K₁)
              · --truc de la limite ponctuelle
                sorry
              · --pareil
                sorry
              · sorry
              · --ça en théorie ça  passe bien
                sorry
              · --ça en théorie ça se passe bien
                sorry
            · constructor
              rw [← F.map_comp, ← F.map_comp]
              rfl
          nonempty_isColimit_coconeOfCompacts := sorry
        }
    }

namespace KSheaf

/-- If `P` is a K-sheaf, this is the evidence that for any `K` a compact subset of `X`,
 `P.obj.coconeOfCompacts K` is a colimit cocone
-/
@[no_expose]
noncomputable def isColimit (P : KSheaf A X) (K : Compacts X) :
    IsColimit (P.obj.coconeOfCompacts K) :=
  (P.property.nonempty_isColimit_coconeOfCompacts K).some

/-- For `K` a compact and `P` a K-sheaf, this is a recipe to build maps from
`P.obj (op K)` by only using the open relatively compact neighbourhoods and not
all the compacts neighbourhoods. -/
noncomputable def descOfOpenClosure (P : KSheaf A X) (K : Compacts X) {Z : A}
    (ι : K.openRcNhdsToCompactNhds_mono.functor.op ⋙ (Set.subtypeVal_monotone _).functor.op ⋙
      P.obj ⟶ (Functor.const _).obj Z) :
    P.obj.obj (op K) ⟶ Z := P.obj.descOfOpenClosure K (P.isColimit K) ι

@[ext]
lemma hom_ext_of_compacts (P : KSheaf A X) {K : Compacts X} {W : A} {f f' : P.obj.obj (op K) ⟶ W}
    (w : ∀ V, dsimp% (P.obj.coconeOfClosureOfOpens K).ι.app V ≫ f =
    (P.obj.coconeOfClosureOfOpens K).ι.app V ≫ f') : f = f' :=
  KPresheaf.hom_ext_of_isColimit_coconeOfCompacts _ (P.isColimit K) w

open Compacts KPresheaf

variable {Y : TopCat.{w}} [T2Space Y] [LocallyCompactSpace Y] {f : X ⟶ Y}
    (pf : IsProperMap f) (F : KSheaf A X)

lemma isKSheaf_pushforward_obj : ((pushforward f pf).obj F.obj).IsKSheaf where
  nonempty_isTerminal := F.property.nonempty_isTerminal
  isPullback h :=
    F.property.isPullback <|
    Lattice.BicartSq.map h <| {
      toFun := properPreimage pf
      map_sup' := by aesop
      map_inf' := by aesop }
  nonempty_isColimit_coconeOfCompacts K :=
    ⟨(Functor.Final.isColimitWhiskerEquiv ((baseChangeCompactNhdsByProperPreimage_mono
       pf K).functor.op) _).symm (F.isColimit (properPreimage pf K))⟩

variable {Y : TopCat.{w}} [T2Space Y] [LocallyCompactSpace Y] (f : X ⟶ Y)
    (pf : IsProperMap f)

/-- The pushforward of a K-presheaf as a functor -/
@[simps!, implicit_reducible]
def pushforward : KSheaf A X ⥤ KSheaf A Y :=
  ObjectProperty.lift _
    (ObjectProperty.ι KPresheaf.IsKSheaf ⋙ (KPresheaf.pushforward f pf))
    (fun F ↦ F.isKSheaf_pushforward_obj pf)

/-- The isomorphism between the pushforwad of identity and the identity functor -/
def pushforwardId [LocallyCompactSpace X] :
    pushforward (𝟙 X) isProperMap_id ≅ 𝟭 (KSheaf A X) := Iso.refl _

/-- The isomorphism between the pushforwad of a composition and the composition of pushforwards -/
def pushforwardComp {Z : TopCat.{w}} [T2Space Z] [LocallyCompactSpace Z] {g : Y ⟶ Z}
    (pg : IsProperMap g) :
    pushforward (A := A) f pf ⋙ pushforward g pg ≅
    pushforward (f ≫ g) (pg.comp pf) := Iso.refl _

end KSheaf

end TopCat
