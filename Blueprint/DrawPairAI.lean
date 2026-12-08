/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
import PandocVerso
import Ninegates.DrawPair

blueprint_attach "prp-incoming-interval" (lean := [
  Ninegates.DrawPair.incoming_interval, Ninegates.DrawPair.draw_residue_eq])
blueprint_attach "def-two-pair-decomposition" (lean := Ninegates.TwoPairDecomposition)
blueprint_attach "prp-bidirectional-two-pair" (lean := Ninegates.bidirectional_iff_twoPair)
blueprint_attach "prp-consecutive-edges" (lean := Ninegates.DrawPair.consecutive_edges)
blueprint_attach "prp-two-pair" (lean := [
  Ninegates.FullSidedWait.bidirectional_or_self, Ninegates.FullSidedWait.twoPair_of_interchanging,
  Ninegates.FullSidedWait.twoPair])
