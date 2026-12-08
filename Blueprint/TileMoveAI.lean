/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
import PandocVerso
import Ninegates.MeldMove

blueprint_attach "prp-tile-moving" (lean := [
  Ninegates.sequentiallyMeldable_move_right_iff, Ninegates.sequentiallyMeldable_move_left_iff,
  Ninegates.move_eq_sequenceHand_add, Ninegates.move_eq_sequenceHand_sub])
blueprint_attach "prp-meldable-tile-moving-step" (lean := [
  Ninegates.meldable_move_three_right_iff, Ninegates.canMoveThreeRight_of_move,
  Ninegates.move_three_right_of_move, Ninegates.meldable_move_intermediate_right,
  Ninegates.moveRight_trip_begin, Ninegates.MeldPlacement.moveRight_seq_begin,
  Ninegates.MeldPlacement.moveRight_canonical, Ninegates.MeldPlacement.hand_moveRight])
blueprint_attach "prp-meldable-tile-moving-interval" (lean := Ninegates.meldable_move_interval)
blueprint_attach "prp-moving-preserves-triplets" (lean := Ninegates.scanTrip_move_three_right_ge)
