/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
import VersoBlueprint
import PandocVerso
import Ninegates.Abundance

blueprint_attach "prp-full-sided-waits-abundant"
  (lean := [Ninegates.Hand.abundanceFloor_apply, Ninegates.drawPair_of_abundanceFloor_le,
    Ninegates.fullSidedWait_of_abundanceFloor_le])
