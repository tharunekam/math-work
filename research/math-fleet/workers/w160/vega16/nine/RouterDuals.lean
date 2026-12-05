import Mathlib

namespace W160NineRouting
open scoped BigOperators
open W160NineMeaning W160LinearMeaning W160AllCells

theorem dual_0 (w : V → ℝ)
    (h0 : 0 ≤ eval 8050390541407713 w)
    (h1 : 0 ≤ eval 8577952144570275 w)
    : 0 ≤ eval 7478172014495076 w := by
  apply implication 1 7478172014495076 [(1, 8050390541407713), (1, 8577952144570275)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_1 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722050969720669 w)
    (h1 : 0 ≤ eval 8577952144570275 w)
    : 0 ≤ eval 9150103025747936 w := by
  apply implication 5 9150103025747936 [(1, 9722050969720669), (1, 8577952144570275)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_2 (w : V → ℝ)
    (h0 : 0 ≤ eval 9700060737165474 w)
    (h1 : 0 ≤ eval 8577952144570275 w)
    (h2 : 0 ≤ eval 9154568717993951 w)
    : 0 ≤ eval 9150103025747936 w := by
  apply implication 5 9150103025747936 [(1, 9700060737165474), (1, 8577952144570275), (5, 9154568717993951)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_3 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722389198395549 w)
    (h1 : 0 ≤ eval 9150103025747936 w)
    : 0 ≤ eval 9722050969720669 w := by
  apply implication 1 9722050969720669 [(1, 9722389198395549), (5, 9150103025747936)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_4 (w : V → ℝ)
    (h0 : 0 ≤ eval 9150238317217824 w)
    (h1 : 0 ≤ eval 9145704979236897 w)
    : 0 ≤ eval 9145772624971809 w := by
  apply implication 1 9145772624971809 [(1, 9150238317217824), (1, 9145704979236897)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_5 (w : V → ℝ)
    (h0 : 0 ≤ eval 9154636363728927 w)
    (h1 : 0 ≤ eval 9150103025747936 w)
    : 0 ≤ eval 9154568717993951 w := by
  apply implication 1 9154568717993951 [(1, 9154636363728927), (1, 9150103025747936)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_6 (w : V → ℝ)
    (h0 : 0 ≤ eval 9986003569338590 w)
    (h1 : 0 ≤ eval 9699727875888994 w)
    : 0 ≤ eval 9427248691935264 w := by
  apply implication 5 9427248691935264 [(1, 9986003569338590), (1, 9699727875888994)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_7 (w : V → ℝ)
    (h0 : 0 ≤ eval 9699727875888994 w)
    (h1 : 0 ≤ eval 9150238317217824 w)
    : 0 ≤ eval 9700066104563554 w := by
  apply implication 1 9700066104563554 [(1, 9699727875888994), (5, 9150238317217824)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_8 (w : V → ℝ)
    (h0 : 0 ≤ eval 9986003569338590 w)
    (h1 : 0 ≤ eval 9699727875888994 w)
    (h2 : 0 ≤ eval 9150238317217824 w)
    : 0 ≤ eval 9427316337670176 w := by
  apply implication 5 9427316337670176 [(1, 9986003569338590), (1, 9699727875888994), (5, 9150238317217824)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_9 (w : V → ℝ)
    (h0 : 0 ≤ eval 10821847203280353 w)
    (h1 : 0 ≤ eval 9150103025748000 w)
    : 0 ≤ eval 10821170745931233 w := by
  apply implication 1 10821170745931233 [(1, 10821847203280353), (10, 9150103025748000)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_10 (w : V → ℝ)
    (h0 : 0 ≤ eval 8600613467076830 w)
    (h1 : 0 ≤ eval 9427248691935264 w)
    : 0 ≤ eval 10272279262788186 w := by
  apply implication 1 10272279262788186 [(3, 8600613467076830), (10, 9427248691935264)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_11 (w : V → ℝ)
    (h0 : 0 ≤ eval 9700066104563554 w)
    (h1 : 0 ≤ eval 8873025005295648 w)
    : 0 ≤ eval 8314337773627234 w := by
  apply implication 1 8314337773627234 [(1, 9700066104563554), (5, 8873025005295648)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_12 (w : V → ℝ)
    (h0 : 0 ≤ eval 8314337773627234 w)
    (h1 : 0 ≤ eval 9427316337670176 w)
    : 0 ≤ eval 9700066104563554 w := by
  apply implication 1 9700066104563554 [(1, 8314337773627234), (5, 9427316337670176)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_13 (w : V → ℝ)
    (h0 : 0 ≤ eval 7478494139685471 w)
    (h1 : 0 ≤ eval 10821170745931233 w)
    : 0 ≤ eval 9150103025748000 w := by
  apply implication 10 9150103025748000 [(1, 7478494139685471), (1, 10821170745931233)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_14 (w : V → ℝ)
    (h0 : 0 ≤ eval 8864560699296351 w)
    (h1 : 0 ≤ eval 9150103025748000 w)
    : 0 ≤ eval 8864222470621791 w := by
  apply implication 1 8864222470621791 [(1, 8864560699296351), (5, 9150103025748000)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_15 (w : V → ℝ)
    (h0 : 0 ≤ eval 8864222470621791 w)
    (h1 : 0 ≤ eval 9150238317217824 w)
    : 0 ≤ eval 8864560699296351 w := by
  apply implication 1 8864560699296351 [(1, 8864222470621791), (5, 9150238317217824)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_16 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722045517146589 w)
    (h1 : 0 ≤ eval 8050390541407713 w)
    : 0 ≤ eval 8622265387071390 w := by
  apply implication 1 8622265387071390 [(1, 9722045517146589), (1, 8050390541407713)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_17 (w : V → ℝ)
    (h0 : 0 ≤ eval 8622265385781465 w)
    (h1 : 0 ≤ eval 9722045517146589 w)
    (h2 : 0 ≤ eval 8600280607090275 w)
    : 0 ≤ eval 8622265387071390 w := by
  apply implication 2 8622265387071390 [(1, 8622265385781465), (1, 9722045517146589), (2, 8600280607090275)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_18 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722045517146589 w)
    (h1 : 0 ≤ eval 9699722507200674 w)
    (h2 : 0 ≤ eval 8600280607090275 w)
    : 0 ≤ eval 9721369059796839 w := by
  apply implication 1 9721369059796839 [(1, 9722045517146589), (2, 9699722507200674), (2, 8600280607090275)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_19 (w : V → ℝ)
    (h0 : 0 ≤ eval 9700060737165474 w)
    (h1 : 0 ≤ eval 8600280607090275 w)
    (h2 : 0 ≤ eval 8577952144570275 w)
    : 0 ≤ eval 8577952145860200 w := by
  apply implication 1 8577952145860200 [(1, 9700060737165474), (1, 8600280607090275), (1, 8577952144570275)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_20 (w : V → ℝ)
    (h0 : 0 ≤ eval 9677732274645474 w)
    (h1 : 0 ≤ eval 8600280607090275 w)
    : 0 ≤ eval 8577952145860200 w := by
  apply implication 1 8577952145860200 [(1, 9677732274645474), (2, 8600280607090275)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_21 (w : V → ℝ)
    (h0 : 0 ≤ eval 10865473168459868 w)
    (h1 : 0 ≤ eval 9677732274645474 w)
    : 0 ≤ eval 10271602721552671 w := by
  apply implication 2 10271602721552671 [(1, 10865473168459868), (1, 9677732274645474)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_22 (w : V → ℝ)
    (h0 : 0 ≤ eval 8006410160183078 w)
    (h1 : 0 ≤ eval 9722050885834909 w)
    : 0 ≤ eval 9150170654963744 w := by
  apply implication 5 9150170654963744 [(1, 8006410160183078), (2, 9722050885834909)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_23 (w : V → ℝ)
    (h0 : 0 ≤ eval 8886223439263391 w)
    (h1 : 0 ≤ eval 9413779675027873 w)
    : 0 ≤ eval 9150103025748000 w := by
  apply implication 5 9150103025748000 [(1, 8886223439263391), (1, 9413779675027873)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_24 (w : V → ℝ)
    (h0 : 0 ≤ eval 8886561667937951 w)
    (h1 : 0 ≤ eval 9145704979236897 w)
    : 0 ≤ eval 8864233206707876 w := by
  apply implication 1 8864233206707876 [(1, 8886561667937951), (5, 9145704979236897)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_25 (w : V → ℝ)
    (h0 : 0 ≤ eval 8886218071865311 w)
    (h1 : 0 ≤ eval 9678070503320034 w)
    : 0 ≤ eval 9414117903702433 w := by
  apply implication 1 9414117903702433 [(1, 8886218071865311), (1, 9678070503320034)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_26 (w : V → ℝ)
    (h0 : 0 ≤ eval 8886561667937951 w)
    (h1 : 0 ≤ eval 9150103025748000 w)
    : 0 ≤ eval 8886223439263391 w := by
  apply implication 1 8886223439263391 [(1, 8886561667937951), (5, 9150103025748000)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_27 (w : V → ℝ)
    (h0 : 0 ≤ eval 8622270839645790 w)
    (h1 : 0 ≤ eval 9414117903702433 w)
    : 0 ≤ eval 8886218071865311 w := by
  apply implication 1 8886218071865311 [(1, 8622270839645790), (1, 9414117903702433)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_28 (w : V → ℝ)
    (h0 : 0 ≤ eval 8622609068320350 w)
    (h1 : 0 ≤ eval 10271602721552671 w)
    : 0 ≤ eval 10865473168459868 w := by
  apply implication 1 10865473168459868 [(1, 8622609068320350), (2, 10271602721552671)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_29 (w : V → ℝ)
    (h0 : 0 ≤ eval 8006410160183078 w)
    (h1 : 0 ≤ eval 9154636363728927 w)
    : 0 ≤ eval 8028738621413153 w := by
  apply implication 1 8028738621413153 [(1, 8006410160183078), (5, 9154636363728927)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_30 (w : V → ℝ)
    (h0 : 0 ≤ eval 9436118872344033 w)
    (h1 : 0 ≤ eval 9413779675027873 w)
    : 0 ≤ eval 9699727875888994 w := by
  apply implication 1 9699727875888994 [(1, 9436118872344033), (1, 9413779675027873)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_31 (w : V → ℝ)
    (h0 : 0 ≤ eval 9699722507200674 w)
    (h1 : 0 ≤ eval 9154636363728927 w)
    (h2 : 0 ≤ eval 9150170654963744 w)
    : 0 ≤ eval 9722050885834909 w := by
  apply implication 1 9722050885834909 [(1, 9699722507200674), (5, 9154636363728927), (5, 9150170654963744)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_32 (w : V → ℝ)
    (h0 : 0 ≤ eval 8600280607090275 w)
    (h1 : 0 ≤ eval 9154636363728927 w)
    : 0 ≤ eval 8622609068320350 w := by
  apply implication 1 8622609068320350 [(1, 8600280607090275), (5, 9154636363728927)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_33 (w : V → ℝ)
    (h0 : 0 ≤ eval 9414123271100513 w)
    (h1 : 0 ≤ eval 9414117903702433 w)
    : 0 ≤ eval 9678070503320034 w := by
  apply implication 1 9678070503320034 [(1, 9414123271100513), (1, 9414117903702433)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_34 (w : V → ℝ)
    (h0 : 0 ≤ eval 8886223439263391 w)
    (h1 : 0 ≤ eval 9678070503320034 w)
    : 0 ≤ eval 9414123271100513 w := by
  apply implication 1 9414123271100513 [(1, 8886223439263391), (1, 9678070503320034)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_35 (w : V → ℝ)
    (h0 : 0 ≤ eval 9154636363728927 w)
    (h1 : 0 ≤ eval 9145772624971809 w)
    : 0 ≤ eval 9150238317217824 w := by
  apply implication 1 9150238317217824 [(1, 9154636363728927), (1, 9145772624971809)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_36 (w : V → ℝ)
    (h0 : 0 ≤ eval 9436118872344033 w)
    (h1 : 0 ≤ eval 9150103025748000 w)
    : 0 ≤ eval 9435780643669473 w := by
  apply implication 1 9435780643669473 [(1, 9436118872344033), (5, 9150103025748000)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_37 (w : V → ℝ)
    (h0 : 0 ≤ eval 8864222470621791 w)
    (h1 : 0 ≤ eval 9699727875888994 w)
    : 0 ≤ eval 9413779675027873 w := by
  apply implication 1 9413779675027873 [(1, 8864222470621791), (1, 9699727875888994)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_38 (w : V → ℝ)
    (h0 : 0 ≤ eval 8886223439263391 w)
    (h1 : 0 ≤ eval 8864222470621791 w)
    (h2 : 0 ≤ eval 9699727875888994 w)
    : 0 ≤ eval 9150103025748000 w := by
  apply implication 5 9150103025748000 [(1, 8886223439263391), (1, 8864222470621791), (1, 9699727875888994)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_39 (w : V → ℝ)
    (h0 : 0 ≤ eval 8886223439263391 w)
    (h1 : 0 ≤ eval 9699727875888994 w)
    : 0 ≤ eval 9435780643669473 w := by
  apply implication 1 9435780643669473 [(1, 8886223439263391), (1, 9699727875888994)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_40 (w : V → ℝ)
    (h0 : 0 ≤ eval 8864222470621791 w)
    (h1 : 0 ≤ eval 9435780643669473 w)
    : 0 ≤ eval 9150103025748000 w := by
  apply implication 5 9150103025748000 [(1, 8864222470621791), (1, 9435780643669473)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_41 (w : V → ℝ)
    (h0 : 0 ≤ eval 9435780643669473 w)
    (h1 : 0 ≤ eval 8600613467076830 w)
    : 0 ≤ eval 8072719002637788 w := by
  apply implication 1 8072719002637788 [(2, 9435780643669473), (3, 8600613467076830)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_42 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722056337119069 w)
    (h1 : 0 ≤ eval 8006410160183078 w)
    : 0 ≤ eval 8578295825819235 w := by
  apply implication 1 8578295825819235 [(1, 9722056337119069), (1, 8006410160183078)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_43 (w : V → ℝ)
    (h0 : 0 ≤ eval 7479170597034591 w)
    (h1 : 0 ≤ eval 9699722507200674 w)
    (h2 : 0 ≤ eval 9722056337119069 w)
    (h3 : 0 ≤ eval 9150170654963744 w)
    : 0 ≤ eval 9722050885834909 w := by
  apply implication 2 9722050885834909 [(1, 7479170597034591), (2, 9699722507200674), (3, 9722056337119069), (10, 9150170654963744)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> assumption

theorem dual_44 (w : V → ℝ)
    (h0 : 0 ≤ eval 10293931182782746 w)
    (h1 : 0 ≤ eval 8028738621413153 w)
    : 0 ≤ eval 9154636363728927 w := by
  apply implication 5 9154636363728927 [(1, 10293931182782746), (1, 8028738621413153)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_45 (w : V → ℝ)
    (h0 : 0 ≤ eval 8886561667937951 w)
    (h1 : 0 ≤ eval 9699727875888994 w)
    : 0 ≤ eval 9436118872344033 w := by
  apply implication 1 9436118872344033 [(1, 8886561667937951), (1, 9699727875888994)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_46 (w : V → ℝ)
    (h0 : 0 ≤ eval 10293931182782746 w)
    (h1 : 0 ≤ eval 8292347624958114 w)
    : 0 ≤ eval 9436108136257948 w := by
  apply implication 1 9436108136257948 [(1, 10293931182782746), (1, 8292347624958114)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_47 (w : V → ℝ)
    (h0 : 0 ≤ eval 8600613467076830 w)
    (h1 : 0 ≤ eval 9436118872344033 w)
    : 0 ≤ eval 8886561667937951 w := by
  apply implication 1 8886561667937951 [(1, 8600613467076830), (1, 9436118872344033)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_48 (w : V → ℝ)
    (h0 : 0 ≤ eval 8600613467076830 w)
    (h1 : 0 ≤ eval 9414117903702433 w)
    : 0 ≤ eval 8864560699296351 w := by
  apply implication 1 8864560699296351 [(1, 8600613467076830), (1, 9414117903702433)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_49 (w : V → ℝ)
    (h0 : 0 ≤ eval 8886223439263391 w)
    (h1 : 0 ≤ eval 8864560699296351 w)
    : 0 ≤ eval 8600613467076830 w := by
  apply implication 1 8600613467076830 [(1, 8886223439263391), (1, 8864560699296351)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_50 (w : V → ℝ)
    (h0 : 0 ≤ eval 10293931182782746 w)
    (h1 : 0 ≤ eval 8886223439263391 w)
    (h2 : 0 ≤ eval 8292347624958114 w)
    : 0 ≤ eval 9154568717994015 w := by
  apply implication 5 9154568717994015 [(1, 10293931182782746), (1, 8886223439263391), (1, 8292347624958114)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_51 (w : V → ℝ)
    (h0 : 0 ≤ eval 8886223439263391 w)
    (h1 : 0 ≤ eval 8864222470621791 w)
    (h2 : 0 ≤ eval 9150238317217824 w)
    : 0 ≤ eval 8600613467076830 w := by
  apply implication 1 8600613467076830 [(1, 8886223439263391), (1, 8864222470621791), (5, 9150238317217824)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_52 (w : V → ℝ)
    (h0 : 0 ≤ eval 9700055368477149 w)
    (h1 : 0 ≤ eval 9699727875888994 w)
    : 0 ≤ eval 10249612572883231 w := by
  apply implication 1 10249612572883231 [(1, 9700055368477149), (1, 9699727875888994)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_53 (w : V → ℝ)
    (h0 : 0 ≤ eval 10271602721552671 w)
    (h1 : 0 ≤ eval 8600280607090275 w)
    : 0 ≤ eval 9721712657160034 w := by
  apply implication 1 9721712657160034 [(1, 10271602721552671), (1, 8600280607090275)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_54 (w : V → ℝ)
    (h0 : 0 ≤ eval 8578295825819235 w)
    (h1 : 0 ≤ eval 9722050885834909 w)
    : 0 ≤ eval 9722056254523229 w := by
  apply implication 1 9722056254523229 [(1, 8578295825819235), (2, 9722050885834909)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_55 (w : V → ℝ)
    (h0 : 0 ≤ eval 10293931182782746 w)
    (h1 : 0 ≤ eval 9150170654963744 w)
    : 0 ≤ eval 9722050885834909 w := by
  apply implication 2 9722050885834909 [(1, 10293931182782746), (5, 9150170654963744)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_56 (w : V → ℝ)
    (h0 : 0 ≤ eval 9700060737165474 w)
    (h1 : 0 ≤ eval 8600280607090275 w)
    (h2 : 0 ≤ eval 9145772641749024 w)
    : 0 ≤ eval 9141374612273121 w := by
  apply implication 5 9141374612273121 [(1, 9700060737165474), (1, 8600280607090275), (10, 9145772641749024)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_57 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722056253233314 w)
    (h1 : 0 ≤ eval 9154499981744160 w)
    : 0 ≤ eval 9765349355845794 w := by
  apply implication 1 9765349355845794 [(1, 9722056253233314), (10, 9154499981744160)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_58 (w : V → ℝ)
    (h0 : 0 ≤ eval 8578285089732510 w)
    (h1 : 0 ≤ eval 9700060737165474 w)
    (h2 : 0 ≤ eval 8600280607090275 w)
    (h3 : 0 ≤ eval 9700066104563874 w)
    : 0 ≤ eval 9678075957184359 w := by
  apply implication 1 9678075957184359 [(1, 8578285089732510), (1, 9700060737165474), (1, 8600280607090275), (2, 9700066104563874)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> assumption

theorem dual_59 (w : V → ℝ)
    (h0 : 0 ≤ eval 9765349355845794 w)
    (h1 : 0 ≤ eval 9145841361221664 w)
    : 0 ≤ eval 9722056253233314 w := by
  apply implication 1 9722056253233314 [(1, 9765349355845794), (10, 9145841361221664)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_60 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722045517146589 w)
    (h1 : 0 ≤ eval 9700066104563874 w)
    (h2 : 0 ≤ eval 9699378909837474 w)
    (h3 : 0 ≤ eval 8600280607090275 w)
    : 0 ≤ eval 9721369059796839 w := by
  apply implication 1 9721369059796839 [(1, 9722045517146589), (1, 9700066104563874), (1, 9699378909837474), (2, 8600280607090275)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> assumption

theorem dual_61 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722056254523229 w)
    (h1 : 0 ≤ eval 9722045517146589 w)
    : 0 ≤ eval 9722050885834909 w := by
  apply implication 2 9722050885834909 [(1, 9722056254523229), (1, 9722045517146589)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_62 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722056254523229 w)
    (h1 : 0 ≤ eval 9722045517146589 w)
    (h2 : 0 ≤ eval 9699722507200674 w)
    (h3 : 0 ≤ eval 8600280607090275 w)
    : 0 ≤ eval 9721712657160034 w := by
  apply implication 2 9721712657160034 [(1, 9722056254523229), (1, 9722045517146589), (2, 9699722507200674), (2, 8600280607090275)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> assumption

theorem dual_63 (w : V → ℝ)
    (h0 : 0 ≤ eval 9700060737165474 w)
    (h1 : 0 ≤ eval 9721369058506914 w)
    (h2 : 0 ≤ eval 8600280607090275 w)
    : 0 ≤ eval 9721369059796839 w := by
  apply implication 1 9721369059796839 [(1, 9700060737165474), (1, 9721369058506914), (1, 8600280607090275)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_64 (w : V → ℝ)
    (h0 : 0 ≤ eval 9700060735875549 w)
    (h1 : 0 ≤ eval 9700060737165474 w)
    (h2 : 0 ≤ eval 8577952144570275 w)
    : 0 ≤ eval 9677732274645474 w := by
  apply implication 1 9677732274645474 [(1, 9700060735875549), (1, 9700060737165474), (1, 8577952144570275)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_65 (w : V → ℝ)
    (h0 : 0 ≤ eval 8577952145860200 w)
    (h1 : 0 ≤ eval 9700060735875549 w)
    : 0 ≤ eval 9677732274645474 w := by
  apply implication 1 9677732274645474 [(1, 8577952145860200), (2, 9700060735875549)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_66 (w : V → ℝ)
    (h0 : 0 ≤ eval 6906962806208679 w)
    (h1 : 0 ≤ eval 9145772641749024 w)
    : 0 ≤ eval 6862982508869799 w := by
  apply implication 1 6862982508869799 [(1, 6906962806208679), (10, 9145772641749024)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_67 (w : V → ℝ)
    (h0 : 0 ≤ eval 9145772641749024 w)
    (h1 : 0 ≤ eval 8868628032264225 w)
    : 0 ≤ eval 8864230002530337 w := by
  apply implication 1 8864230002530337 [(1, 9145772641749024), (1, 8868628032264225)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_68 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722389197105624 w)
    (h1 : 0 ≤ eval 6906962806208679 w)
    : 0 ≤ eval 7479181331831391 w := by
  apply implication 1 7479181331831391 [(1, 9722389197105624), (1, 6906962806208679)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_69 (w : V → ℝ)
    (h0 : 0 ≤ eval 7434868174505956 w)
    (h1 : 0 ≤ eval 9721712657160034 w)
    : 0 ≤ eval 8577952145860200 w := by
  apply implication 1 8577952145860200 [(1, 7434868174505956), (2, 9721712657160034)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_70 (w : V → ℝ)
    (h0 : 0 ≤ eval 7434868174505956 w)
    (h1 : 0 ≤ eval 9700060735875549 w)
    (h2 : 0 ≤ eval 9721712657160034 w)
    : 0 ≤ eval 9677732274645474 w := by
  apply implication 1 9677732274645474 [(1, 7434868174505956), (2, 9700060735875549), (2, 9721712657160034)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_71 (w : V → ℝ)
    (h0 : 0 ≤ eval 9700060735875549 w)
    (h1 : 0 ≤ eval 9721712657160034 w)
    : 0 ≤ eval 10271602721552671 w := by
  apply implication 1 10271602721552671 [(1, 9700060735875549), (1, 9721712657160034)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_72 (w : V → ℝ)
    (h0 : 0 ≤ eval 8600285974488675 w)
    (h1 : 0 ≤ eval 9145772641749024 w)
    : 0 ≤ eval 8578295825819235 w := by
  apply implication 1 8578295825819235 [(1, 8600285974488675), (5, 9145772641749024)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_73 (w : V → ℝ)
    (h0 : 0 ≤ eval 8600285974488675 w)
    (h1 : 0 ≤ eval 9722050885834909 w)
    (h2 : 0 ≤ eval 9145772641749024 w)
    : 0 ≤ eval 9722056254523229 w := by
  apply implication 1 9722056254523229 [(1, 8600285974488675), (2, 9722050885834909), (5, 9145772641749024)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_74 (w : V → ℝ)
    (h0 : 0 ≤ eval 8577952145860200 w)
    (h1 : 0 ≤ eval 8578628685805790 w)
    : 0 ≤ eval 7434868174505956 w := by
  apply implication 1 7434868174505956 [(1, 8577952145860200), (2, 8578628685805790)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_75 (w : V → ℝ)
    (h0 : 0 ≤ eval 10248941485511721 w)
    (h1 : 0 ≤ eval 8600285974488675 w)
    : 0 ≤ eval 9150104099485601 w := by
  apply implication 15 9150104099485601 [(1, 10248941485511721), (2, 8600285974488675)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_76 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722389197105624 w)
    (h1 : 0 ≤ eval 11393378536757145 w)
    : 0 ≤ eval 9713255949662301 w := by
  apply implication 5 9713255949662301 [(1, 9722389197105624), (1, 11393378536757145)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_77 (w : V → ℝ)
    (h0 : 0 ≤ eval 8577952145860200 w)
    (h1 : 0 ≤ eval 9700055368477149 w)
    (h2 : 0 ≤ eval 9722056337119069 w)
    : 0 ≤ eval 11393378536757145 w := by
  apply implication 1 11393378536757145 [(1, 8577952145860200), (2, 9700055368477149), (3, 9722056337119069)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_78 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722389197105624 w)
    (h1 : 0 ≤ eval 7434868174505956 w)
    : 0 ≤ eval 8578628685805790 w := by
  apply implication 2 8578628685805790 [(1, 9722389197105624), (1, 7434868174505956)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_79 (w : V → ℝ)
    (h0 : 0 ≤ eval 9700055368477149 w)
    (h1 : 0 ≤ eval 9150104099485601 w)
    : 0 ≤ eval 9699722508490594 w := by
  apply implication 1 9699722508490594 [(1, 9700055368477149), (5, 9150104099485601)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_80 (w : V → ℝ)
    (h0 : 0 ≤ eval 10865473168459868 w)
    (h1 : 0 ≤ eval 8578628685805790 w)
    : 0 ≤ eval 9722389197105624 w := by
  apply implication 1 9722389197105624 [(1, 10865473168459868), (2, 8578628685805790)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_81 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722050885834909 w)
    (h1 : 0 ≤ eval 9150103025747937 w)
    : 0 ≤ eval 9721712657160034 w := by
  apply implication 1 9721712657160034 [(1, 9722050885834909), (5, 9150103025747937)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_82 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722056337119069 w)
    (h1 : 0 ≤ eval 9721712657160034 w)
    (h2 : 0 ≤ eval 8578295825819235 w)
    : 0 ≤ eval 9721390617145959 w := by
  apply implication 1 9721390617145959 [(1, 9722056337119069), (2, 9721712657160034), (2, 8578295825819235)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_83 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722056337119069 w)
    (h1 : 0 ≤ eval 9721712657160034 w)
    (h2 : 0 ≤ eval 9150237243480223 w)
    (h3 : 0 ≤ eval 9150170654963744 w)
    : 0 ≤ eval 9722050885834909 w := by
  apply implication 2 9722050885834909 [(1, 9722056337119069), (1, 9721712657160034), (5, 9150237243480223), (5, 9150170654963744)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> assumption

theorem dual_84 (w : V → ℝ)
    (h0 : 0 ≤ eval 9700055368477149 w)
    (h1 : 0 ≤ eval 9150170671740897 w)
    : 0 ≤ eval 9700055369767074 w := by
  apply implication 1 9700055369767074 [(1, 9700055368477149), (5, 9150170671740897)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_85 (w : V → ℝ)
    (h0 : 0 ≤ eval 9150170671740897 w)
    (h1 : 0 ≤ eval 9145772641749024 w)
    : 0 ≤ eval 9141374612273121 w := by
  apply implication 1 9141374612273121 [(1, 9150170671740897), (2, 9145772641749024)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_86 (w : V → ℝ)
    (h0 : 0 ≤ eval 8578285089732510 w)
    (h1 : 0 ≤ eval 9700066104563874 w)
    (h2 : 0 ≤ eval 9150170671740897 w)
    : 0 ≤ eval 9678075957184359 w := by
  apply implication 1 9678075957184359 [(1, 8578285089732510), (2, 9700066104563874), (5, 9150170671740897)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_87 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722045517146589 w)
    (h1 : 0 ≤ eval 9150103025747937 w)
    : 0 ≤ eval 9721369059796839 w := by
  apply implication 1 9721369059796839 [(1, 9722045517146589), (10, 9150103025747937)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_88 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722056254523229 w)
    (h1 : 0 ≤ eval 9722045517146589 w)
    (h2 : 0 ≤ eval 9150103025747937 w)
    : 0 ≤ eval 9721712657160034 w := by
  apply implication 2 9721712657160034 [(1, 9722056254523229), (1, 9722045517146589), (10, 9150103025747937)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_89 (w : V → ℝ)
    (h0 : 0 ≤ eval 9721369059796839 w)
    (h1 : 0 ≤ eval 9150238317217887 w)
    : 0 ≤ eval 9722045517146589 w := by
  apply implication 1 9722045517146589 [(1, 9721369059796839), (10, 9150238317217887)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_90 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722056254523229 w)
    (h1 : 0 ≤ eval 9721369059796839 w)
    (h2 : 0 ≤ eval 9150238317217887 w)
    : 0 ≤ eval 9722050885834909 w := by
  apply implication 2 9722050885834909 [(1, 9722056254523229), (1, 9721369059796839), (10, 9150238317217887)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_91 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722056254523229 w)
    (h1 : 0 ≤ eval 9721369059796839 w)
    : 0 ≤ eval 9721712657160034 w := by
  apply implication 2 9721712657160034 [(1, 9722056254523229), (1, 9721369059796839)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_92 (w : V → ℝ)
    (h0 : 0 ≤ eval 9721712657160034 w)
    (h1 : 0 ≤ eval 9150238317217887 w)
    : 0 ≤ eval 9722050885834909 w := by
  apply implication 1 9722050885834909 [(1, 9721712657160034), (5, 9150238317217887)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_93 (w : V → ℝ)
    (h0 : 0 ≤ eval 8578972283168985 w)
    (h1 : 0 ≤ eval 9721712657160034 w)
    : 0 ≤ eval 9722056254523229 w := by
  apply implication 1 9722056254523229 [(1, 8578972283168985), (2, 9721712657160034)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_94 (w : V → ℝ)
    (h0 : 0 ≤ eval 8577597811120365 w)
    (h1 : 0 ≤ eval 10821160011134433 w)
    (h2 : 0 ≤ eval 8314676002302114 w)
    : 0 ≤ eval 9699378912417324 w := by
  apply implication 2 9699378912417324 [(1, 8577597811120365), (3, 10821160011134433), (4, 8314676002302114)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_95 (w : V → ℝ)
    (h0 : 0 ≤ eval 10821160011134433 w)
    (h1 : 0 ≤ eval 8577597811120365 w)
    : 0 ≤ eval 9699378911127399 w := by
  apply implication 2 9699378911127399 [(1, 10821160011134433), (1, 8577597811120365)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_96 (w : V → ℝ)
    (h0 : 0 ≤ eval 8600962431838425 w)
    (h1 : 0 ≤ eval 9150101952010273 w)
    : 0 ≤ eval 8050723400104353 w := by
  apply implication 1 8050723400104353 [(2, 8600962431838425), (15, 9150101952010273)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_97 (w : V → ℝ)
    (h0 : 0 ≤ eval 8600618834475230 w)
    (h1 : 0 ≤ eval 9150239390955551 w)
    : 0 ≤ eval 8600962431838425 w := by
  apply implication 1 8600962431838425 [(1, 8600618834475230), (5, 9150239390955551)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_98 (w : V → ℝ)
    (h0 : 0 ≤ eval 9699378911127399 w)
    (h1 : 0 ≤ eval 9150170671740897 w)
    : 0 ≤ eval 9699378912417324 w := by
  apply implication 1 9699378912417324 [(1, 9699378911127399), (5, 9150170671740897)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_99 (w : V → ℝ)
    (h0 : 0 ≤ eval 7479181331831391 w)
    (h1 : 0 ≤ eval 9699378911127399 w)
    : 0 ≤ eval 8028389571475878 w := by
  apply implication 1 8028389571475878 [(1, 7479181331831391), (1, 9699378911127399)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_100 (w : V → ℝ)
    (h0 : 0 ≤ eval 8868763323734175 w)
    (h1 : 0 ≤ eval 9145772641749024 w)
    : 0 ≤ eval 8864365294000287 w := by
  apply implication 1 8864365294000287 [(1, 8868763323734175), (1, 9145772641749024)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_101 (w : V → ℝ)
    (h0 : 0 ≤ eval 8578966830594585 w)
    (h1 : 0 ≤ eval 9150170671740897 w)
    : 0 ≤ eval 8578966831884510 w := by
  apply implication 1 8578966831884510 [(1, 8578966830594585), (5, 9150170671740897)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_102 (w : V → ℝ)
    (h0 : 0 ≤ eval 8578966830594585 w)
    (h1 : 0 ≤ eval 9699722507200674 w)
    (h2 : 0 ≤ eval 9150170671740897 w)
    : 0 ≤ eval 9678070504609959 w := by
  apply implication 1 9678070504609959 [(1, 8578966830594585), (2, 9699722507200674), (10, 9150170671740897)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_103 (w : V → ℝ)
    (h0 : 0 ≤ eval 10865140308473313 w)
    (h1 : 0 ≤ eval 6862982508869799 w)
    : 0 ≤ eval 8577952145860200 w := by
  apply implication 1 8577952145860200 [(1, 10865140308473313), (1, 6862982508869799)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_104 (w : V → ℝ)
    (h0 : 0 ≤ eval 10865140308473313 w)
    (h1 : 0 ≤ eval 6862982508869799 w)
    (h2 : 0 ≤ eval 9700060735875549 w)
    : 0 ≤ eval 9677732274645474 w := by
  apply implication 1 9677732274645474 [(1, 10865140308473313), (1, 6862982508869799), (2, 9700060735875549)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_105 (w : V → ℝ)
    (h0 : 0 ≤ eval 6862982508869799 w)
    (h1 : 0 ≤ eval 9154568701216800 w)
    : 0 ≤ eval 6906962806208679 w := by
  apply implication 1 6906962806208679 [(1, 6862982508869799), (10, 9154568701216800)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_106 (w : V → ℝ)
    (h0 : 0 ≤ eval 8578295825819235 w)
    (h1 : 0 ≤ eval 9150238317217887 w)
    : 0 ≤ eval 8578972283168985 w := by
  apply implication 1 8578972283168985 [(1, 8578295825819235), (10, 9150238317217887)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_107 (w : V → ℝ)
    (h0 : 0 ≤ eval 8622265385781465 w)
    (h1 : 0 ≤ eval 10865140308473313 w)
    (h2 : 0 ≤ eval 8292685853632674 w)
    : 0 ≤ eval 8622265387071390 w := by
  apply implication 1 8622265387071390 [(1, 8622265385781465), (1, 10865140308473313), (2, 8292685853632674)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_108 (w : V → ℝ)
    (h0 : 0 ≤ eval 10865140308473313 w)
    (h1 : 0 ≤ eval 9721369058506914 w)
    (h2 : 0 ≤ eval 8292685853632674 w)
    : 0 ≤ eval 9721369059796839 w := by
  apply implication 1 9721369059796839 [(1, 10865140308473313), (1, 9721369058506914), (2, 8292685853632674)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_109 (w : V → ℝ)
    (h0 : 0 ≤ eval 8578972283168985 w)
    (h1 : 0 ≤ eval 9722045517146589 w)
    : 0 ≤ eval 9150238317217887 w := by
  apply implication 10 9150238317217887 [(1, 8578972283168985), (1, 9722045517146589)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_110 (w : V → ℝ)
    (h0 : 0 ≤ eval 8578972283168985 w)
    (h1 : 0 ≤ eval 8578285088442595 w)
    : 0 ≤ eval 8006743102765473 w := by
  apply implication 2 8006743102765473 [(1, 8578972283168985), (3, 8578285088442595)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_111 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722056254523229 w)
    (h1 : 0 ≤ eval 9722045517146589 w)
    (h2 : 0 ≤ eval 8578628685805790 w)
    : 0 ≤ eval 9150238317217887 w := by
  apply implication 10 9150238317217887 [(1, 9722056254523229), (1, 9722045517146589), (2, 8578628685805790)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_112 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722056254523229 w)
    (h1 : 0 ≤ eval 8578628685805790 w)
    : 0 ≤ eval 8578972283168985 w := by
  apply implication 1 8578972283168985 [(1, 9722056254523229), (2, 8578628685805790)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_113 (w : V → ℝ)
    (h0 : 0 ≤ eval 8577952144570275 w)
    (h1 : 0 ≤ eval 9150170671740897 w)
    : 0 ≤ eval 8577952145860200 w := by
  apply implication 1 8577952145860200 [(1, 8577952144570275), (5, 9150170671740897)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_114 (w : V → ℝ)
    (h0 : 0 ≤ eval 7435201034492511 w)
    (h1 : 0 ≤ eval 8577952145860200 w)
    : 0 ≤ eval 6862982508869799 w := by
  apply implication 1 6862982508869799 [(1, 7435201034492511), (1, 8577952145860200)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_115 (w : V → ℝ)
    (h0 : 0 ≤ eval 7435201034492511 w)
    (h1 : 0 ≤ eval 8577952145860200 w)
    (h2 : 0 ≤ eval 9154568701216800 w)
    : 0 ≤ eval 6906962806208679 w := by
  apply implication 1 6906962806208679 [(1, 7435201034492511), (1, 8577952145860200), (10, 9154568701216800)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_116 (w : V → ℝ)
    (h0 : 0 ≤ eval 9154568701216800 w)
    (h1 : 0 ≤ eval 8864230002530337 w)
    : 0 ≤ eval 8868628032264225 w := by
  apply implication 1 8868628032264225 [(1, 9154568701216800), (1, 8864230002530337)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_117 (w : V → ℝ)
    (h0 : 0 ≤ eval 8578289333835747 w)
    (h1 : 0 ≤ eval 9150238317217887 w)
    : 0 ≤ eval 8578559916775647 w := by
  apply implication 1 8578559916775647 [(1, 8578289333835747), (4, 9150238317217887)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_118 (w : V → ℝ)
    (h0 : 0 ≤ eval 8864365294000287 w)
    (h1 : 0 ≤ eval 9154568701216800 w)
    : 0 ≤ eval 8868763323734175 w := by
  apply implication 1 8868763323734175 [(1, 8864365294000287), (1, 9154568701216800)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_119 (w : V → ℝ)
    (h0 : 0 ≤ eval 8578295825819235 w)
    (h1 : 0 ≤ eval 9721369059796839 w)
    : 0 ≤ eval 9150103025747937 w := by
  apply implication 10 9150103025747937 [(1, 8578295825819235), (1, 9721369059796839)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_120 (w : V → ℝ)
    (h0 : 0 ≤ eval 9721369059796839 w)
    (h1 : 0 ≤ eval 7435201034492511 w)
    (h2 : 0 ≤ eval 9721712739755874 w)
    : 0 ≤ eval 8578285088442595 w := by
  apply implication 3 8578285088442595 [(1, 9721369059796839), (2, 7435201034492511), (2, 9721712739755874)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_121 (w : V → ℝ)
    (h0 : 0 ≤ eval 9700060735875549 w)
    (h1 : 0 ≤ eval 8622265387071390 w)
    (h2 : 0 ≤ eval 9700060737165474 w)
    : 0 ≤ eval 9722045517146589 w := by
  apply implication 1 9722045517146589 [(1, 9700060735875549), (1, 8622265387071390), (1, 9700060737165474)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_122 (w : V → ℝ)
    (h0 : 0 ≤ eval 8578972283168985 w)
    (h1 : 0 ≤ eval 9150103025747937 w)
    : 0 ≤ eval 8578295825819235 w := by
  apply implication 1 8578295825819235 [(1, 8578972283168985), (10, 9150103025747937)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_123 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722052009130077 w)
    (h1 : 0 ≤ eval 9150170671740897 w)
    (h2 : 0 ≤ eval 8864365294000287 w)
    : 0 ≤ eval 9150238317217887 w := by
  apply implication 4 9150238317217887 [(1, 9722052009130077), (1, 9150170671740897), (2, 8864365294000287)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_124 (w : V → ℝ)
    (h0 : 0 ≤ eval 8577952145860200 w)
    (h1 : 0 ≤ eval 9700060737165474 w)
    (h2 : 0 ≤ eval 9150170671224927 w)
    : 0 ≤ eval 9677732274645474 w := by
  apply implication 1 9677732274645474 [(1, 8577952145860200), (2, 9700060737165474), (10, 9150170671224927)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_125 (w : V → ℝ)
    (h0 : 0 ≤ eval 8577952145860200 w)
    (h1 : 0 ≤ eval 9150170671224927 w)
    : 0 ≤ eval 8577952144570275 w := by
  apply implication 1 8577952144570275 [(1, 8577952145860200), (5, 9150170671224927)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_126 (w : V → ℝ)
    (h0 : 0 ≤ eval 9145772641749024 w)
    (h1 : 0 ≤ eval 8868628032522210 w)
    : 0 ≤ eval 8864230002788322 w := by
  apply implication 1 8864230002788322 [(1, 9145772641749024), (1, 8868628032522210)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_127 (w : V → ℝ)
    (h0 : 0 ≤ eval 9154568701216800 w)
    (h1 : 0 ≤ eval 8864230002788322 w)
    : 0 ≤ eval 8868628032522210 w := by
  apply implication 1 8868628032522210 [(1, 9154568701216800), (1, 8864230002788322)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_128 (w : V → ℝ)
    (h0 : 0 ≤ eval 9713255949662301 w)
    (h1 : 0 ≤ eval 8578289333835747 w)
    : 0 ≤ eval 9145772641749024 w := by
  apply implication 2 9145772641749024 [(1, 9713255949662301), (1, 8578289333835747)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_129 (w : V → ℝ)
    (h0 : 0 ≤ eval 8028400308852518 w)
    (h1 : 0 ≤ eval 9431713310701599 w)
    : 0 ≤ eval 9436113504945953 w := by
  apply implication 1 9436113504945953 [(1, 8028400308852518), (5, 9431713310701599)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_130 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722056337119069 w)
    (h1 : 0 ≤ eval 8028400308852518 w)
    : 0 ≤ eval 8600285974488675 w := by
  apply implication 1 8600285974488675 [(1, 9722056337119069), (1, 8028400308852518)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_131 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722052009130077 w)
    (h1 : 0 ≤ eval 9145772641749024 w)
    : 0 ≤ eval 9713255949662301 w := by
  apply implication 1 9713255949662301 [(1, 9722052009130077), (2, 9145772641749024)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_132 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722050884544669 w)
    (h1 : 0 ≤ eval 8578295825819235 w)
    : 0 ≤ eval 9150171744962528 w := by
  apply implication 5 9150171744962528 [(1, 9722050884544669), (1, 8578295825819235)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_133 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722050884544669 w)
    (h1 : 0 ≤ eval 9150103025747937 w)
    : 0 ≤ eval 9721712655869794 w := by
  apply implication 1 9721712655869794 [(1, 9722050884544669), (5, 9150103025747937)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_134 (w : V → ℝ)
    (h0 : 0 ≤ eval 10293931182782746 w)
    (h1 : 0 ≤ eval 8864230002530337 w)
    : 0 ≤ eval 8864227838019871 w := by
  apply implication 1 8864227838019871 [(1, 10293931182782746), (5, 8864230002530337)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_135 (w : V → ℝ)
    (h0 : 0 ≤ eval 8864227838019871 w)
    (h1 : 0 ≤ eval 9436111340435487 w)
    : 0 ≤ eval 10293931182782746 w := by
  apply implication 1 10293931182782746 [(1, 8864227838019871), (5, 9436111340435487)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_136 (w : V → ℝ)
    (h0 : 0 ≤ eval 10271941034113306 w)
    (h1 : 0 ≤ eval 9436113504945953 w)
    : 0 ≤ eval 9431713310701599 w := by
  apply implication 5 9431713310701599 [(1, 10271941034113306), (1, 9436113504945953)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_137 (w : V → ℝ)
    (h0 : 0 ≤ eval 10271941034113306 w)
    (h1 : 0 ≤ eval 9436113504945953 w)
    (h2 : 0 ≤ eval 9154568701216800 w)
    : 0 ≤ eval 9436111340435487 w := by
  apply implication 5 9436111340435487 [(1, 10271941034113306), (1, 9436113504945953), (5, 9154568701216800)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_138 (w : V → ℝ)
    (h0 : 0 ≤ eval 9700055368477149 w)
    (h1 : 0 ≤ eval 9150170671224927 w)
    : 0 ≤ eval 9700055367187224 w := by
  apply implication 1 9700055367187224 [(1, 9700055368477149), (5, 9150170671224927)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_139 (w : V → ℝ)
    (h0 : 0 ≤ eval 9700055368477149 w)
    (h1 : 0 ≤ eval 9436113504945953 w)
    : 0 ≤ eval 9985998201940190 w := by
  apply implication 1 9985998201940190 [(1, 9700055368477149), (1, 9436113504945953)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_140 (w : V → ℝ)
    (h0 : 0 ≤ eval 8600285974488675 w)
    (h1 : 0 ≤ eval 9150169598003296 w)
    : 0 ≤ eval 8600280607090595 w := by
  apply implication 1 8600280607090595 [(1, 8600285974488675), (5, 9150169598003296)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_141 (w : V → ℝ)
    (h0 : 0 ≤ eval 8600280607090595 w)
    (h1 : 0 ≤ eval 9150171744962528 w)
    : 0 ≤ eval 8600285974488675 w := by
  apply implication 1 8600285974488675 [(1, 8600280607090595), (5, 9150171744962528)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_142 (w : V → ℝ)
    (h0 : 0 ≤ eval 10271941034113306 w)
    (h1 : 0 ≤ eval 9154568701216800 w)
    : 0 ≤ eval 10293931182782746 w := by
  apply implication 1 10293931182782746 [(1, 10271941034113306), (5, 9154568701216800)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_143 (w : V → ℝ)
    (h0 : 0 ≤ eval 10271941034113306 w)
    (h1 : 0 ≤ eval 8864227838019871 w)
    : 0 ≤ eval 9700055367187224 w := by
  apply implication 1 9700055367187224 [(1, 10271941034113306), (2, 8864227838019871)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_144 (w : V → ℝ)
    (h0 : 0 ≤ eval 9985998201940190 w)
    (h1 : 0 ≤ eval 8864227838019871 w)
    : 0 ≤ eval 9700055368477149 w := by
  apply implication 1 9700055368477149 [(1, 9985998201940190), (1, 8864227838019871)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_145 (w : V → ℝ)
    (h0 : 0 ≤ eval 9150170671224927 w)
    (h1 : 0 ≤ eval 9141374612273121 w)
    : 0 ≤ eval 9145772641749024 w := by
  apply implication 2 9145772641749024 [(1, 9150170671224927), (1, 9141374612273121)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_146 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722045517146589 w)
    (h1 : 0 ≤ eval 9141374612273121 w)
    (h2 : 0 ≤ eval 9150170671224927 w)
    (h3 : 0 ≤ eval 9150103025747937 w)
    : 0 ≤ eval 9699378909837474 w := by
  apply implication 2 9699378909837474 [(2, 9722045517146589), (5, 9141374612273121), (15, 9150170671224927), (20, 9150103025747937)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> assumption

theorem dual_147 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722056337119069 w)
    (h1 : 0 ≤ eval 6906619294021794 w)
    (h2 : 0 ≤ eval 9678075957184359 w)
    : 0 ≤ eval 8578290458421155 w := by
  apply implication 2 8578290458421155 [(1, 9722056337119069), (1, 6906619294021794), (1, 9678075957184359)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_148 (w : V → ℝ)
    (h0 : 0 ≤ eval 8886217986689311 w)
    (h1 : 0 ≤ eval 9145772641749024 w)
    : 0 ≤ eval 8864227838019871 w := by
  apply implication 1 8864227838019871 [(1, 8886217986689311), (5, 9145772641749024)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_149 (w : V → ℝ)
    (h0 : 0 ≤ eval 8864227838019871 w)
    (h1 : 0 ≤ eval 9154568701216800 w)
    : 0 ≤ eval 8886217986689311 w := by
  apply implication 1 8886217986689311 [(1, 8864227838019871), (5, 9154568701216800)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_150 (w : V → ℝ)
    (h0 : 0 ≤ eval 8622265385781465 w)
    (h1 : 0 ≤ eval 9699722508490599 w)
    : 0 ≤ eval 9721369059796839 w := by
  apply implication 1 9721369059796839 [(1, 8622265385781465), (2, 9699722508490599)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_151 (w : V → ℝ)
    (h0 : 0 ≤ eval 11393722048944030 w)
    (h1 : 0 ≤ eval 8314337773627554 w)
    : 0 ≤ eval 9722056253233314 w := by
  apply implication 1 9722056253233314 [(1, 11393722048944030), (2, 8314337773627554)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_152 (w : V → ℝ)
    (h0 : 0 ≤ eval 8534991987120030 w)
    (h1 : 0 ≤ eval 11393722048944030 w)
    (h2 : 0 ≤ eval 8314337773627554 w)
    : 0 ≤ eval 9700409701927074 w := by
  apply implication 2 9700409701927074 [(1, 8534991987120030), (3, 11393722048944030), (6, 8314337773627554)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_153 (w : V → ℝ)
    (h0 : 0 ≤ eval 8622265385781465 w)
    (h1 : 0 ≤ eval 8578290458421155 w)
    : 0 ≤ eval 7478504959657951 w := by
  apply implication 1 7478504959657951 [(1, 8622265385781465), (2, 8578290458421155)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_154 (w : V → ℝ)
    (h0 : 0 ≤ eval 7478504959657951 w)
    (h1 : 0 ≤ eval 9722050884544669 w)
    : 0 ≤ eval 8622265385781465 w := by
  apply implication 1 8622265385781465 [(1, 7478504959657951), (2, 9722050884544669)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_155 (w : V → ℝ)
    (h0 : 0 ≤ eval 7478504959657951 w)
    (h1 : 0 ≤ eval 9722050884544669 w)
    (h2 : 0 ≤ eval 9699722508490599 w)
    : 0 ≤ eval 9721369059796839 w := by
  apply implication 1 9721369059796839 [(1, 7478504959657951), (2, 9722050884544669), (2, 9699722508490599)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_156 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722056251942749 w)
    (h1 : 0 ≤ eval 9722045517146589 w)
    (h2 : 0 ≤ eval 9150103025747937 w)
    : 0 ≤ eval 9721712655869794 w := by
  apply implication 2 9721712655869794 [(1, 9722056251942749), (1, 9722045517146589), (10, 9150103025747937)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_157 (w : V → ℝ)
    (h0 : 0 ≤ eval 9700060737165474 w)
    (h1 : 0 ≤ eval 9150238317217887 w)
    (h2 : 0 ≤ eval 9154499981744160 w)
    : 0 ≤ eval 9722045517146589 w := by
  apply implication 1 9722045517146589 [(1, 9700060737165474), (5, 9150238317217887), (5, 9154499981744160)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_158 (w : V → ℝ)
    (h0 : 0 ≤ eval 8534991987120030 w)
    (h1 : 0 ≤ eval 9721369059796839 w)
    (h2 : 0 ≤ eval 9150170671224927 w)
    : 0 ≤ eval 9699378909837474 w := by
  apply implication 2 9699378909837474 [(1, 8534991987120030), (3, 9721369059796839), (15, 9150170671224927)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_159 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722056251942749 w)
    (h1 : 0 ≤ eval 9721369059796839 w)
    : 0 ≤ eval 9721712655869794 w := by
  apply implication 2 9721712655869794 [(1, 9722056251942749), (1, 9721369059796839)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_160 (w : V → ℝ)
    (h0 : 0 ≤ eval 9699378911127399 w)
    (h1 : 0 ≤ eval 9150170671224927 w)
    : 0 ≤ eval 9699378909837474 w := by
  apply implication 1 9699378909837474 [(1, 9699378911127399), (5, 9150170671224927)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_161 (w : V → ℝ)
    (h0 : 0 ≤ eval 9699378911127399 w)
    (h1 : 0 ≤ eval 9150307036432478 w)
    : 0 ≤ eval 9700060735875229 w := by
  apply implication 1 9700060735875229 [(1, 9699378911127399), (5, 9150307036432478)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_162 (w : V → ℝ)
    (h0 : 0 ≤ eval 9436113504945953 w)
    (h1 : 0 ≤ eval 8868763323734175 w)
    : 0 ≤ eval 8029076766202268 w := by
  apply implication 1 8029076766202268 [(1, 9436113504945953), (5, 8868763323734175)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_163 (w : V → ℝ)
    (h0 : 0 ≤ eval 8029076766202268 w)
    (h1 : 0 ≤ eval 8864227838019871 w)
    : 0 ≤ eval 8868763323734175 w := by
  apply implication 5 8868763323734175 [(1, 8029076766202268), (1, 8864227838019871)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_164 (w : V → ℝ)
    (h0 : 0 ≤ eval 8600962431838425 w)
    (h1 : 0 ≤ eval 9700060735875229 w)
    : 0 ≤ eval 9150307036432478 w := by
  apply implication 5 9150307036432478 [(1, 8600962431838425), (1, 9700060735875229)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_165 (w : V → ℝ)
    (h0 : 0 ≤ eval 9145772641749024 w)
    (h1 : 0 ≤ eval 8868763323992160 w)
    : 0 ≤ eval 8864365294258272 w := by
  apply implication 1 8864365294258272 [(1, 9145772641749024), (1, 8868763323992160)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_166 (w : V → ℝ)
    (h0 : 0 ≤ eval 8864227838019871 w)
    (h1 : 0 ≤ eval 9435976048965537 w)
    : 0 ≤ eval 10293254725432996 w := by
  apply implication 1 10293254725432996 [(1, 8864227838019871), (5, 9435976048965537)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_167 (w : V → ℝ)
    (h0 : 0 ≤ eval 10293254725432996 w)
    (h1 : 0 ≤ eval 8864365294000287 w)
    : 0 ≤ eval 8864227838019871 w := by
  apply implication 1 8864227838019871 [(1, 10293254725432996), (5, 8864365294000287)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_168 (w : V → ℝ)
    (h0 : 0 ≤ eval 9154568701216800 w)
    (h1 : 0 ≤ eval 8864365294258272 w)
    : 0 ≤ eval 8868763323992160 w := by
  apply implication 1 8868763323992160 [(1, 9154568701216800), (1, 8864365294258272)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_169 (w : V → ℝ)
    (h0 : 0 ≤ eval 8578966830594585 w)
    (h1 : 0 ≤ eval 9699722508490599 w)
    : 0 ≤ eval 9678070504609959 w := by
  apply implication 1 9678070504609959 [(1, 8578966830594585), (2, 9699722508490599)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_170 (w : V → ℝ)
    (h0 : 0 ≤ eval 8578966830594585 w)
    (h1 : 0 ≤ eval 8578290458421155 w)
    : 0 ≤ eval 7435206404471071 w := by
  apply implication 1 7435206404471071 [(1, 8578966830594585), (2, 8578290458421155)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_171 (w : V → ℝ)
    (h0 : 0 ≤ eval 8578966831884510 w)
    (h1 : 0 ≤ eval 9699722507200674 w)
    (h2 : 0 ≤ eval 9699722508490599 w)
    : 0 ≤ eval 9678070504609959 w := by
  apply implication 1 9678070504609959 [(1, 8578966831884510), (1, 9699722507200674), (1, 9699722508490599)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_172 (w : V → ℝ)
    (h0 : 0 ≤ eval 8578972283168985 w)
    (h1 : 0 ≤ eval 9721712655869794 w)
    : 0 ≤ eval 9722056251942749 w := by
  apply implication 1 9722056251942749 [(1, 8578972283168985), (2, 9721712655869794)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_173 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722050884544669 w)
    (h1 : 0 ≤ eval 9699722508490599 w)
    : 0 ≤ eval 10271602721552356 w := by
  apply implication 1 10271602721552356 [(1, 9722050884544669), (1, 9699722508490599)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_174 (w : V → ℝ)
    (h0 : 0 ≤ eval 8578972283168985 w)
    (h1 : 0 ≤ eval 6863320738834914 w)
    (h2 : 0 ≤ eval 9722050884544669 w)
    : 0 ≤ eval 8578966830594585 w := by
  apply implication 2 8578966830594585 [(1, 8578972283168985), (1, 6863320738834914), (3, 9722050884544669)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_175 (w : V → ℝ)
    (h0 : 0 ≤ eval 8578972283168985 w)
    (h1 : 0 ≤ eval 6863320738834914 w)
    (h2 : 0 ≤ eval 9722050884544669 w)
    (h3 : 0 ≤ eval 9699722508490599 w)
    : 0 ≤ eval 9678070504609959 w := by
  apply implication 2 9678070504609959 [(1, 8578972283168985), (1, 6863320738834914), (3, 9722050884544669), (4, 9699722508490599)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> assumption

theorem dual_176 (w : V → ℝ)
    (h0 : 0 ≤ eval 7435206404471071 w)
    (h1 : 0 ≤ eval 9722050884544669 w)
    : 0 ≤ eval 8578966830594585 w := by
  apply implication 1 8578966830594585 [(1, 7435206404471071), (2, 9722050884544669)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_177 (w : V → ℝ)
    (h0 : 0 ≤ eval 7435206404471071 w)
    (h1 : 0 ≤ eval 9722050884544669 w)
    (h2 : 0 ≤ eval 9699722508490599 w)
    : 0 ≤ eval 9678070504609959 w := by
  apply implication 1 9678070504609959 [(1, 7435206404471071), (2, 9722050884544669), (2, 9699722508490599)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_178 (w : V → ℝ)
    (h0 : 0 ≤ eval 6907295751370914 w)
    (h1 : 0 ≤ eval 9150103025748000 w)
    : 0 ≤ eval 6906619294021794 w := by
  apply implication 1 6906619294021794 [(1, 6907295751370914), (10, 9150103025748000)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_179 (w : V → ℝ)
    (h0 : 0 ≤ eval 9721369059796839 w)
    (h1 : 0 ≤ eval 8600618834475225 w)
    : 0 ≤ eval 8622265385781465 w := by
  apply implication 1 8622265385781465 [(1, 9721369059796839), (2, 8600618834475225)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_180 (w : V → ℝ)
    (h0 : 0 ≤ eval 8600618834475225 w)
    (h1 : 0 ≤ eval 8622265387071390 w)
    (h2 : 0 ≤ eval 9699722507200674 w)
    : 0 ≤ eval 8622265385781465 w := by
  apply implication 1 8622265385781465 [(1, 8600618834475225), (1, 8622265387071390), (1, 9699722507200674)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_181 (w : V → ℝ)
    (h0 : 0 ≤ eval 10821836383307873 w)
    (h1 : 0 ≤ eval 9721369059796839 w)
    (h2 : 0 ≤ eval 8600618834475225 w)
    : 0 ≤ eval 9722050884544669 w := by
  apply implication 2 9722050884544669 [(1, 10821836383307873), (1, 9721369059796839), (2, 8600618834475225)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_182 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722056251942749 w)
    (h1 : 0 ≤ eval 9721369059796839 w)
    (h2 : 0 ≤ eval 8600618834475225 w)
    (h3 : 0 ≤ eval 9700060737165474 w)
    : 0 ≤ eval 9722050884544669 w := by
  apply implication 2 9722050884544669 [(1, 9722056251942749), (1, 9721369059796839), (2, 8600618834475225), (2, 9700060737165474)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> assumption

theorem dual_183 (w : V → ℝ)
    (h0 : 0 ≤ eval 8578972283168985 w)
    (h1 : 0 ≤ eval 8599937009727395 w)
    : 0 ≤ eval 8028738621413468 w := by
  apply implication 1 8028738621413468 [(1, 8578972283168985), (1, 8599937009727395)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_184 (w : V → ℝ)
    (h0 : 0 ≤ eval 8578972283168985 w)
    (h1 : 0 ≤ eval 10271602721552356 w)
    : 0 ≤ eval 9700404333238429 w := by
  apply implication 1 9700404333238429 [(1, 8578972283168985), (1, 10271602721552356)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_185 (w : V → ℝ)
    (h0 : 0 ≤ eval 8600618834475225 w)
    (h1 : 0 ≤ eval 8599937009727395 w)
    : 0 ≤ eval 8050385172719708 w := by
  apply implication 1 8050385172719708 [(1, 8600618834475225), (1, 8599937009727395)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_186 (w : V → ℝ)
    (h0 : 0 ≤ eval 8292685853632674 w)
    (h1 : 0 ≤ eval 10271602721552356 w)
    : 0 ≤ eval 9414117903702118 w := by
  apply implication 1 9414117903702118 [(1, 8292685853632674), (1, 10271602721552356)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_187 (w : V → ℝ)
    (h0 : 0 ≤ eval 8600618834475225 w)
    (h1 : 0 ≤ eval 10271602721552356 w)
    : 0 ≤ eval 9722050884544669 w := by
  apply implication 1 9722050884544669 [(1, 8600618834475225), (1, 10271602721552356)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_188 (w : V → ℝ)
    (h0 : 0 ≤ eval 8600618834475225 w)
    (h1 : 0 ≤ eval 8599937009727395 w)
    (h2 : 0 ≤ eval 10271602721552356 w)
    (h3 : 0 ≤ eval 9150171744962528 w)
    : 0 ≤ eval 9721712655869794 w := by
  apply implication 2 9721712655869794 [(1, 8600618834475225), (1, 8599937009727395), (2, 10271602721552356), (5, 9150171744962528)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> assumption

theorem dual_189 (w : V → ℝ)
    (h0 : 0 ≤ eval 7478494139684841 w)
    (h1 : 0 ≤ eval 9150103025748000 w)
    : 0 ≤ eval 7477817682335721 w := by
  apply implication 1 7477817682335721 [(1, 7478494139684841), (10, 9150103025748000)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_190 (w : V → ℝ)
    (h0 : 0 ≤ eval 8863884241946601 w)
    (h1 : 0 ≤ eval 9150103025748000 w)
    : 0 ≤ eval 8863546013272041 w := by
  apply implication 1 8863546013272041 [(1, 8863884241946601), (5, 9150103025748000)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_191 (w : V → ℝ)
    (h0 : 0 ≤ eval 8600618834475225 w)
    (h1 : 0 ≤ eval 9721712655869794 w)
    (h2 : 0 ≤ eval 9700060737165474 w)
    : 0 ≤ eval 9722050884544669 w := by
  apply implication 1 9722050884544669 [(1, 8600618834475225), (1, 9721712655869794), (1, 9700060737165474)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_192 (w : V → ℝ)
    (h0 : 0 ≤ eval 9700404333238429 w)
    (h1 : 0 ≤ eval 6863320738834914 w)
    (h2 : 0 ≤ eval 10271602721552356 w)
    (h3 : 0 ≤ eval 8600618834475225 w)
    : 0 ≤ eval 8578966830594585 w := by
  apply implication 2 8578966830594585 [(1, 9700404333238429), (1, 6863320738834914), (2, 10271602721552356), (3, 8600618834475225)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> assumption

theorem dual_193 (w : V → ℝ)
    (h0 : 0 ≤ eval 8600618834475225 w)
    (h1 : 0 ≤ eval 8292685853632674 w)
    (h2 : 0 ≤ eval 10271602721552356 w)
    (h3 : 0 ≤ eval 8863884241946601 w)
    (h4 : 0 ≤ eval 9722056337119069 w)
    : 0 ≤ eval 9722050968430434 w := by
  apply implication 1 9722050968430434 [(1, 8600618834475225), (1, 8292685853632674), (1, 10271602721552356), (1, 8863884241946601), (2, 9722056337119069)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem dual_194 (w : V → ℝ)
    (h0 : 0 ≤ eval 7435206404471071 w)
    (h1 : 0 ≤ eval 10271602721552356 w)
    : 0 ≤ eval 9678070504609959 w := by
  apply implication 1 9678070504609959 [(1, 7435206404471071), (2, 10271602721552356)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_195 (w : V → ℝ)
    (h0 : 0 ≤ eval 7435206404471071 w)
    (h1 : 0 ≤ eval 8600618834475225 w)
    (h2 : 0 ≤ eval 10271602721552356 w)
    : 0 ≤ eval 8578966830594585 w := by
  apply implication 1 8578966830594585 [(1, 7435206404471071), (2, 8600618834475225), (2, 10271602721552356)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_196 (w : V → ℝ)
    (h0 : 0 ≤ eval 9678070504609959 w)
    (h1 : 0 ≤ eval 8600618834475225 w)
    : 0 ≤ eval 8578966830594585 w := by
  apply implication 1 8578966830594585 [(1, 9678070504609959), (2, 8600618834475225)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_197 (w : V → ℝ)
    (h0 : 0 ≤ eval 8600618834475225 w)
    (h1 : 0 ≤ eval 9700404333238429 w)
    (h2 : 0 ≤ eval 9722056337119069 w)
    (h3 : 0 ≤ eval 8863884241946601 w)
    : 0 ≤ eval 9722050968430434 w := by
  apply implication 1 9722050968430434 [(1, 8600618834475225), (1, 9700404333238429), (2, 9722056337119069), (2, 8863884241946601)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> assumption

theorem dual_198 (w : V → ℝ)
    (h0 : 0 ≤ eval 9678070504609959 w)
    (h1 : 0 ≤ eval 8028738621413468 w)
    : 0 ≤ eval 7435206404471071 w := by
  apply implication 1 7435206404471071 [(1, 9678070504609959), (2, 8028738621413468)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_199 (w : V → ℝ)
    (h0 : 0 ≤ eval 9700404333238429 w)
    (h1 : 0 ≤ eval 8863884241946601 w)
    : 0 ≤ eval 9414117903702118 w := by
  apply implication 1 9414117903702118 [(1, 9700404333238429), (1, 8863884241946601)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_200 (w : V → ℝ)
    (h0 : 0 ≤ eval 9436457101019223 w)
    (h1 : 0 ≤ eval 8292685853632674 w)
    (h2 : 0 ≤ eval 9721712655869794 w)
    : 0 ≤ eval 9722056251942749 w := by
  apply implication 1 9722056251942749 [(1, 9436457101019223), (1, 8292685853632674), (2, 9721712655869794)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_201 (w : V → ℝ)
    (h0 : 0 ≤ eval 9436457101019223 w)
    (h1 : 0 ≤ eval 8292685853632674 w)
    : 0 ≤ eval 8578972283168985 w := by
  apply implication 1 8578972283168985 [(1, 9436457101019223), (1, 8292685853632674)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_202 (w : V → ℝ)
    (h0 : 0 ≤ eval 10865134938494753 w)
    (h1 : 0 ≤ eval 8028738621413468 w)
    : 0 ≤ eval 8622270838355865 w := by
  apply implication 1 8622270838355865 [(1, 10865134938494753), (2, 8028738621413468)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_203 (w : V → ℝ)
    (h0 : 0 ≤ eval 9436457101019223 w)
    (h1 : 0 ≤ eval 9414117903702118 w)
    : 0 ≤ eval 9700404333238429 w := by
  apply implication 1 9700404333238429 [(1, 9436457101019223), (1, 9414117903702118)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_204 (w : V → ℝ)
    (h0 : 0 ≤ eval 8622270838355865 w)
    (h1 : 0 ≤ eval 7435206404471071 w)
    : 0 ≤ eval 8028738621413468 w := by
  apply implication 2 8028738621413468 [(1, 8622270838355865), (1, 7435206404471071)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_205 (w : V → ℝ)
    (h0 : 0 ≤ eval 9678070504609959 w)
    (h1 : 0 ≤ eval 8886223439263706 w)
    (h2 : 0 ≤ eval 8292685853632674 w)
    : 0 ≤ eval 7435206404471071 w := by
  apply implication 1 7435206404471071 [(1, 9678070504609959), (2, 8886223439263706), (2, 8292685853632674)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_206 (w : V → ℝ)
    (h0 : 0 ≤ eval 8622609067030425 w)
    (h1 : 0 ≤ eval 9414123272390753 w)
    : 0 ≤ eval 8886561667938266 w := by
  apply implication 1 8886561667938266 [(1, 8622609067030425), (1, 9414123272390753)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_207 (w : V → ℝ)
    (h0 : 0 ≤ eval 8886561667938266 w)
    (h1 : 0 ≤ eval 8886218070575071 w)
    : 0 ≤ eval 8622609067030425 w := by
  apply implication 1 8622609067030425 [(1, 8886561667938266), (1, 8886218070575071)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_208 (w : V → ℝ)
    (h0 : 0 ≤ eval 7523505394304976 w)
    (h1 : 0 ≤ eval 9700060737165474 w)
    (h2 : 0 ≤ eval 8292347624958114 w)
    (h3 : 0 ≤ eval 10271602721552356 w)
    (h4 : 0 ≤ eval 9150103025748000 w)
    : 0 ≤ eval 9150169598003296 w := by
  apply implication 5 9150169598003296 [(1, 7523505394304976), (2, 9700060737165474), (2, 8292347624958114), (2, 10271602721552356), (5, 9150103025748000)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem dual_209 (w : V → ℝ)
    (h0 : 0 ≤ eval 7523505394304976 w)
    (h1 : 0 ≤ eval 8292347624958114 w)
    (h2 : 0 ≤ eval 10271602721552356 w)
    (h3 : 0 ≤ eval 9150103025748000 w)
    : 0 ≤ eval 10293249272858596 w := by
  apply implication 1 10293249272858596 [(1, 7523505394304976), (2, 8292347624958114), (4, 10271602721552356), (5, 9150103025748000)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> assumption

theorem dual_210 (w : V → ℝ)
    (h0 : 0 ≤ eval 7523505394304976 w)
    (h1 : 0 ≤ eval 9414117903702118 w)
    (h2 : 0 ≤ eval 9150103025748000 w)
    : 0 ≤ eval 8050385172719708 w := by
  apply implication 1 8050385172719708 [(1, 7523505394304976), (2, 9414117903702118), (15, 9150103025748000)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_211 (w : V → ℝ)
    (h0 : 0 ≤ eval 7523505394304976 w)
    (h1 : 0 ≤ eval 9413779675027558 w)
    : 0 ≤ eval 8314332404938914 w := by
  apply implication 1 8314332404938914 [(1, 7523505394304976), (3, 9413779675027558)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_212 (w : V → ℝ)
    (h0 : 0 ≤ eval 9985665340663715 w)
    (h1 : 0 ≤ eval 8873092651030560 w)
    : 0 ≤ eval 9435769907582758 w := by
  apply implication 1 9435769907582758 [(2, 9985665340663715), (5, 8873092651030560)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_213 (w : V → ℝ)
    (h0 : 0 ≤ eval 8314676002302109 w)
    (h1 : 0 ≤ eval 8600275238401955 w)
    : 0 ≤ eval 8873092651030560 w := by
  apply implication 5 8873092651030560 [(1, 8314676002302109), (1, 8600275238401955)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_214 (w : V → ℝ)
    (h0 : 0 ≤ eval 8578285091023075 w)
    (h1 : 0 ≤ eval 9721712655869794 w)
    : 0 ≤ eval 9721369059796839 w := by
  apply implication 1 9721369059796839 [(1, 8578285091023075), (2, 9721712655869794)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_215 (w : V → ℝ)
    (h0 : 0 ≤ eval 8600618834475225 w)
    (h1 : 0 ≤ eval 10249956170246116 w)
    (h2 : 0 ≤ eval 10271602721552356 w)
    : 0 ≤ eval 10821836383307873 w := by
  apply implication 1 10821836383307873 [(1, 8600618834475225), (1, 10249956170246116), (1, 10271602721552356)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_216 (w : V → ℝ)
    (h0 : 0 ≤ eval 9721369059796839 w)
    (h1 : 0 ≤ eval 8578628687096030 w)
    : 0 ≤ eval 8578285091023075 w := by
  apply implication 1 8578285091023075 [(1, 9721369059796839), (2, 8578628687096030)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_217 (w : V → ℝ)
    (h0 : 0 ≤ eval 8886561667938266 w)
    (h1 : 0 ≤ eval 10249956170246116 w)
    : 0 ≤ eval 9986347166701470 w := by
  apply implication 1 9986347166701470 [(1, 8886561667938266), (1, 10249956170246116)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_218 (w : V → ℝ)
    (h0 : 0 ≤ eval 8600618834475225 w)
    (h1 : 0 ≤ eval 8578966831884510 w)
    (h2 : 0 ≤ eval 9699722507200674 w)
    : 0 ≤ eval 8578966830594585 w := by
  apply implication 1 8578966830594585 [(1, 8600618834475225), (1, 8578966831884510), (1, 9699722507200674)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_219 (w : V → ℝ)
    (h0 : 0 ≤ eval 6906619294021794 w)
    (h1 : 0 ≤ eval 9150238317217824 w)
    : 0 ≤ eval 6907295751370914 w := by
  apply implication 1 6907295751370914 [(1, 6906619294021794), (10, 9150238317217824)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_220 (w : V → ℝ)
    (h0 : 0 ≤ eval 8050385172719708 w)
    (h1 : 0 ≤ eval 10821836383307873 w)
    : 0 ≤ eval 9722050884544669 w := by
  apply implication 1 9722050884544669 [(1, 8050385172719708), (1, 10821836383307873)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_221 (w : V → ℝ)
    (h0 : 0 ≤ eval 8050385172719708 w)
    (h1 : 0 ≤ eval 9700060737165474 w)
    : 0 ≤ eval 9150169598003296 w := by
  apply implication 5 9150169598003296 [(1, 8050385172719708), (2, 9700060737165474)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_222 (w : V → ℝ)
    (h0 : 0 ≤ eval 8050385172719708 w)
    (h1 : 0 ≤ eval 10271602721552356 w)
    : 0 ≤ eval 10293249272858596 w := by
  apply implication 1 10293249272858596 [(1, 8050385172719708), (2, 10271602721552356)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_223 (w : V → ℝ)
    (h0 : 0 ≤ eval 7477817682335721 w)
    (h1 : 0 ≤ eval 9150238317217824 w)
    : 0 ≤ eval 7478494139684841 w := by
  apply implication 1 7478494139684841 [(1, 7477817682335721), (10, 9150238317217824)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_224 (w : V → ℝ)
    (h0 : 0 ≤ eval 8599937009727395 w)
    (h1 : 0 ≤ eval 9413779675027558 w)
    : 0 ≤ eval 8863546013272041 w := by
  apply implication 1 8863546013272041 [(1, 8599937009727395), (1, 9413779675027558)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_225 (w : V → ℝ)
    (h0 : 0 ≤ eval 8886561667938266 w)
    (h1 : 0 ≤ eval 8863546013272041 w)
    : 0 ≤ eval 8599937009727395 w := by
  apply implication 1 8599937009727395 [(1, 8886561667938266), (1, 8863546013272041)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_226 (w : V → ℝ)
    (h0 : 0 ≤ eval 9986347166701470 w)
    (h1 : 0 ≤ eval 8050385172719708 w)
    : 0 ≤ eval 7523167165630416 w := by
  apply implication 1 7523167165630416 [(2, 9986347166701470), (3, 8050385172719708)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_227 (w : V → ℝ)
    (h0 : 0 ≤ eval 9722056337119069 w)
    (h1 : 0 ≤ eval 9985665340663715 w)
    (h2 : 0 ≤ eval 9145840270706784 w)
    : 0 ≤ eval 9427316337670176 w := by
  apply implication 5 9427316337670176 [(1, 9722056337119069), (1, 9985665340663715), (5, 9145840270706784)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_228 (w : V → ℝ)
    (h0 : 0 ≤ eval 9721374511081314 w)
    (h1 : 0 ≤ eval 9150238317217823 w)
    : 0 ≤ eval 9721712739755869 w := by
  apply implication 1 9721712739755869 [(1, 9721374511081314), (5, 9150238317217823)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_229 (w : V → ℝ)
    (h0 : 0 ≤ eval 8051066998757463 w)
    (h1 : 0 ≤ eval 8578966831884510 w)
    : 0 ≤ eval 7479863159159061 w := by
  apply implication 1 7479863159159061 [(1, 8051066998757463), (1, 8578966831884510)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_230 (w : V → ℝ)
    (h0 : 0 ≤ eval 9721712739755869 w)
    (h1 : 0 ≤ eval 8578966831884510 w)
    : 0 ≤ eval 9150238317217823 w := by
  apply implication 5 9150238317217823 [(1, 9721712739755869), (1, 8578966831884510)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_231 (w : V → ℝ)
    (h0 : 0 ≤ eval 8578966831884510 w)
    (h1 : 0 ≤ eval 9699722507200674 w)
    (h2 : 0 ≤ eval 9154568717993951 w)
    : 0 ≤ eval 9150238317217823 w := by
  apply implication 5 9150238317217823 [(1, 8578966831884510), (1, 9699722507200674), (5, 9154568717993951)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem dual_232 (w : V → ℝ)
    (h0 : 0 ≤ eval 9721369059796839 w)
    (h1 : 0 ≤ eval 8051066998757463 w)
    : 0 ≤ eval 7523161714345941 w := by
  apply implication 1 7523161714345941 [(1, 9721369059796839), (2, 8051066998757463)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_233 (w : V → ℝ)
    (h0 : 0 ≤ eval 8863546013272041 w)
    (h1 : 0 ≤ eval 9150238317217824 w)
    : 0 ≤ eval 8863884241946601 w := by
  apply implication 1 8863884241946601 [(1, 8863546013272041), (5, 9150238317217824)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_234 (w : V → ℝ)
    (h0 : 0 ≤ eval 8864909664057626 w)
    (h1 : 0 ≤ eval 8873025005295648 w)
    : 0 ≤ eval 8314676002302109 w := by
  apply implication 2 8314676002302109 [(1, 8864909664057626), (5, 8873025005295648)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_235 (w : V → ℝ)
    (h0 : 0 ≤ eval 9150238317217823 w)
    (h1 : 0 ≤ eval 9154501072259040 w)
    : 0 ≤ eval 9154568717993951 w := by
  apply implication 1 9154568717993951 [(1, 9150238317217823), (1, 9154501072259040)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_236 (w : V → ℝ)
    (h0 : 0 ≤ eval 9699722507200674 w)
    (h1 : 0 ≤ eval 9154501072259040 w)
    : 0 ≤ eval 9721374511081314 w := by
  apply implication 1 9721374511081314 [(1, 9699722507200674), (5, 9154501072259040)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem dual_237 (w : V → ℝ)
    (h0 : 0 ≤ eval 8314676002302109 w)
    (h1 : 0 ≤ eval 9427316337670176 w)
    : 0 ≤ eval 9700404333238429 w := by
  apply implication 1 9700404333238429 [(1, 8314676002302109), (5, 9427316337670176)] w (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

end W160NineRouting
