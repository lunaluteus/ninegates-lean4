/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
import PandocVerso
import Ninegates.Classification.Structure

blueprint_attach "prp-meldable-split" (lean := Ninegates.meldable_split)
blueprint_attach "prp-waits-across-missing-rank" (lean := Ninegates.waits_across_missing_rank)
blueprint_attach "prp-interior-positive" (lean := Ninegates.FullSidedWait.interior_positive)
blueprint_attach "def-boundary-interior-multiplicities"
  (lean := [Ninegates.Rank.IsInterior, Ninegates.Rank.IsBoundary,
    Ninegates.IsBoundaryClass, Ninegates.IsInteriorClass])
blueprint_attach "prp-incoming-edges-both-sides" (lean := Ninegates.incoming_edges_both_sides)
blueprint_attach "prp-class-size-lower-bounds"
  (lean := Ninegates.FullSidedWait.classSize_lower_bound)
blueprint_attach "prp-no-m-le-n-full-wait" (lean := Ninegates.not_fullSidedWait_of_le)
blueprint_attach "prp-class-sizes-n-plus-one"
  (lean := Ninegates.FullSidedWait.classSizes_n_plus_one)
blueprint_attach "prp-unique-pair-ranks"
  (lean := [Ninegates.FullSidedWait.pillars, Ninegates.FullSidedWait.fixedClass_pair_unique,
    Ninegates.FullSidedWait.fixedClass_multiplicity_le_two])
blueprint_attach "prp-draw-pair-n-plus-one" (lean := Ninegates.FullSidedWait.draw_pair_n_plus_one)
