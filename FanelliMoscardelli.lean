/-
Copyright 2026 The Fanelli-Moscardelli Formalization Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FanelliMoscardelli.Problem2_Defs
public import FanelliMoscardelli.Problem2_Bounds
public import FanelliMoscardelli.Problem2_Upper_Tutte
public import FanelliMoscardelli.Problem2_Upper
public import FanelliMoscardelli.Problem2_Upper_CaseIb
public import FanelliMoscardelli.Problem2_Upper_UltraIb
public import FanelliMoscardelli.Problem2_Upper_Bridge
public import FanelliMoscardelli.Problem2_Round3
public import FanelliMoscardelli.Problem2_Round3_Asymp
public import FanelliMoscardelli.Problem2_Round4_Forcing
public import FanelliMoscardelli.Problem2_Round4_Asymp
public import FanelliMoscardelli.Problem2_Round5_Bridge
public import FanelliMoscardelli.Problem2_Round5_Asymp
public import FanelliMoscardelli.Problem2_Round6_HmForcing
public import FanelliMoscardelli.Problem2_Round6_Endgame
public import FanelliMoscardelli.Problem2_Round7_Dichotomy
public import FanelliMoscardelli.Problem2_Round7_Disproof
public import FanelliMoscardelli.MathlibBridge

/-!
# Fanelli-Moscardelli Root Module

Exports the full formalization of the disproof and exact threshold characterization
`K(N) = ⌈N / 2⌉ - 1` (`N ≥ 13`) for the Fanelli-Moscardelli approximate stable roommates
threshold conjecture, together with `FanelliMoscardelliBridge`.
-/
