/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
import PandocVerso
import Ninegates.Scan

blueprint_attach "prp-class-size-sum-congruence" (lean := [
  Ninegates.Hand.size_eq_classSize,
  Ninegates.Hand.rankSum_modEq_classSize,
  Ninegates.Hand.rankSum_modEq_classSize_sub,
  Ninegates.Hand.classSize_modEq_iff])

blueprint_attach "def-meld-placement" (lean := [
  Ninegates.VirtuallySequentiallyMeldable,
  Ninegates.SequentiallyMeldable,
  Ninegates.VirtuallyTripletMeldable,
  Ninegates.TripletMeldable,
  Ninegates.MeldPlacement,
  Ninegates.MeldPlacement.hand,
  Ninegates.MeldPlacement.Nonneg,
  Ninegates.VirtuallyMeldable,
  Ninegates.Meldable])

blueprint_attach "prp-virtual-seq-placement" (lean := [
  Ninegates.sequenceCoeff_recurrence,
  Ninegates.eq_sequenceCoeff_of_recurrence,
  Ninegates.sequenceCoeff_closed_form,
  Ninegates.sequenceCoeff_penultimate,
  Ninegates.sequenceCoeff_last,
  Ninegates.sequenceHand_injective,
  Ninegates.virtuallySequentiallyMeldable_iff,
  Ninegates.sequentiallyMeldable_iff])

blueprint_attach "def-canonical-meld-placement" (lean := Ninegates.MeldPlacement.Canonical)

blueprint_attach "prp-meld-placement-canonicalization" (lean := [
  Ninegates.MeldPlacement.normalize_seq,
  Ninegates.MeldPlacement.normalize_trip,
  Ninegates.MeldPlacement.normalize_canonical,
  Ninegates.MeldPlacement.hand_normalize,
  Ninegates.MeldPlacement.normalize_nonneg])

blueprint_attach "def-meldable-scan" (lean := [
  Ninegates.scanSeq,
  Ninegates.scanTrip])

blueprint_attach "prp-canonical-meld-placement" (lean := [
  Ninegates.scanSeq_recurrence,
  Ninegates.scanSeq_closed_form,
  Ninegates.scanSeq_penultimate,
  Ninegates.scanSeq_last,
  Ninegates.MeldPlacement.Canonical.eq_scanPlacement,
  Ninegates.virtuallyMeldable_iff_scan,
  Ninegates.VirtuallyMeldable.existsUnique_canonical,
  Ninegates.virtuallyMeldable_iff_classSize,
  Ninegates.virtuallyMeldable_iff_size_rankSum,
  Ninegates.meldable_iff_scan,
  Ninegates.Meldable.existsUnique_canonical])

blueprint_attach "prp-canonical-sequence-congruence" (lean := Ninegates.scanSeq_congr_iff)
