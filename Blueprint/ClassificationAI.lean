/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
import PandocVerso
import Ninegates.Classification.Main

blueprint_attach "thm-main" (lean := [
  Ninegates.fullSidedWait_order_one_iff, Ninegates.liveFullSidedWait_order_one_iff,
  Ninegates.card_fullSidedWait_order_one, Ninegates.fullSidedWait_n_plus_one_iff,
  Ninegates.card_fullSidedWait_n_plus_one, Ninegates.liveFullSidedWait_n_plus_one_iff,
  Ninegates.familyHand_reverse, Ninegates.familyHand_e_order_two])
