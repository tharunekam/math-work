prelude
import SmallProjectiveOrders

namespace SmallProjectiveOrders.Checks

set_option maxRecDepth 131072
set_option maxHeartbeats 40000000

theorem successorTable001 : (List.range 3).all (fun j => exactSuccessors (1+j)) = true := rfl
theorem successorTable004 : (List.range 3).all (fun j => exactSuccessors (4+j)) = true := rfl
theorem successorTable007 : (List.range 3).all (fun j => exactSuccessors (7+j)) = true := rfl
theorem successorTable010 : (List.range 3).all (fun j => exactSuccessors (10+j)) = true := rfl
theorem successorTable013 : (List.range 3).all (fun j => exactSuccessors (13+j)) = true := rfl
theorem successorTable016 : (List.range 3).all (fun j => exactSuccessors (16+j)) = true := rfl
theorem successorTable019 : (List.range 3).all (fun j => exactSuccessors (19+j)) = true := rfl
theorem successorTable022 : (List.range 3).all (fun j => exactSuccessors (22+j)) = true := rfl
theorem successorTable025 : (List.range 3).all (fun j => exactSuccessors (25+j)) = true := rfl
theorem successorTable028 : (List.range 3).all (fun j => exactSuccessors (28+j)) = true := rfl
theorem successorTable031 : (List.range 3).all (fun j => exactSuccessors (31+j)) = true := rfl
theorem successorTable034 : (List.range 3).all (fun j => exactSuccessors (34+j)) = true := rfl
theorem successorTable037 : (List.range 3).all (fun j => exactSuccessors (37+j)) = true := rfl
theorem successorTable040 : (List.range 3).all (fun j => exactSuccessors (40+j)) = true := rfl
theorem successorTable043 : (List.range 3).all (fun j => exactSuccessors (43+j)) = true := rfl
theorem successorTable046 : (List.range 3).all (fun j => exactSuccessors (46+j)) = true := rfl
theorem successorTable049 : (List.range 3).all (fun j => exactSuccessors (49+j)) = true := rfl
theorem successorTable052 : (List.range 3).all (fun j => exactSuccessors (52+j)) = true := rfl
theorem successorTable055 : (List.range 3).all (fun j => exactSuccessors (55+j)) = true := rfl
theorem successorTable058 : (List.range 3).all (fun j => exactSuccessors (58+j)) = true := rfl
theorem successorTable061 : (List.range 3).all (fun j => exactSuccessors (61+j)) = true := rfl
theorem successorTable064 : (List.range 3).all (fun j => exactSuccessors (64+j)) = true := rfl
theorem successorTable067 : (List.range 3).all (fun j => exactSuccessors (67+j)) = true := rfl
theorem successorTable070 : (List.range 3).all (fun j => exactSuccessors (70+j)) = true := rfl
theorem successorTable073 : (List.range 3).all (fun j => exactSuccessors (73+j)) = true := rfl
theorem successorTable076 : (List.range 3).all (fun j => exactSuccessors (76+j)) = true := rfl
theorem successorTable079 : (List.range 3).all (fun j => exactSuccessors (79+j)) = true := rfl
theorem successorTable082 : (List.range 3).all (fun j => exactSuccessors (82+j)) = true := rfl
theorem successorTable085 : (List.range 3).all (fun j => exactSuccessors (85+j)) = true := rfl
theorem successorTable088 : (List.range 3).all (fun j => exactSuccessors (88+j)) = true := rfl
theorem successorTable091 : (List.range 3).all (fun j => exactSuccessors (91+j)) = true := rfl
theorem successorTable094 : (List.range 3).all (fun j => exactSuccessors (94+j)) = true := rfl
theorem successorTable097 : (List.range 3).all (fun j => exactSuccessors (97+j)) = true := rfl
theorem successorTable100 : (List.range 3).all (fun j => exactSuccessors (100+j)) = true := rfl
theorem successorTable103 : (List.range 3).all (fun j => exactSuccessors (103+j)) = true := rfl
theorem successorTable106 : (List.range 3).all (fun j => exactSuccessors (106+j)) = true := rfl
theorem successorTable109 : (List.range 3).all (fun j => exactSuccessors (109+j)) = true := rfl
theorem successorTable112 : (List.range 3).all (fun j => exactSuccessors (112+j)) = true := rfl
theorem successorTable115 : (List.range 3).all (fun j => exactSuccessors (115+j)) = true := rfl
theorem successorTable118 : (List.range 3).all (fun j => exactSuccessors (118+j)) = true := rfl
theorem successorTable121 : (List.range 3).all (fun j => exactSuccessors (121+j)) = true := rfl
theorem successorTable124 : (List.range 3).all (fun j => exactSuccessors (124+j)) = true := rfl
theorem successorTable127 : (List.range 3).all (fun j => exactSuccessors (127+j)) = true := rfl
theorem successorTable130 : (List.range 3).all (fun j => exactSuccessors (130+j)) = true := rfl
theorem successorTable133 : (List.range 3).all (fun j => exactSuccessors (133+j)) = true := rfl
theorem successorTable136 : (List.range 3).all (fun j => exactSuccessors (136+j)) = true := rfl
theorem successorTable139 : (List.range 3).all (fun j => exactSuccessors (139+j)) = true := rfl
theorem successorTable142 : (List.range 3).all (fun j => exactSuccessors (142+j)) = true := rfl
theorem line003part000 : (((successors 3).drop 0).take 1).all (planeSizes 3) = true := rfl
theorem line003part001 : (((successors 3).drop 1).take 1).all (planeSizes 3) = true := rfl
theorem line003part002 : (((successors 3).drop 2).take 1).all (planeSizes 3) = true := rfl
theorem line003part003 : (((successors 3).drop 3).take 1).all (planeSizes 3) = true := rfl
theorem line003part004 : (((successors 3).drop 4).take 1).all (planeSizes 3) = true := rfl
theorem line003part005 : (((successors 3).drop 5).take 1).all (planeSizes 3) = true := rfl
theorem line003part006 : (((successors 3).drop 6).take 1).all (planeSizes 3) = true := rfl
theorem line003part007 : (((successors 3).drop 7).take 1).all (planeSizes 3) = true := rfl
theorem line003part008 : (((successors 3).drop 8).take 1).all (planeSizes 3) = true := rfl
theorem line003part009 : (((successors 3).drop 9).take 1).all (planeSizes 3) = true := rfl
theorem line003part010 : (((successors 3).drop 10).take 1).all (planeSizes 3) = true := rfl
theorem line003part011 : (((successors 3).drop 11).take 1).all (planeSizes 3) = true := rfl
theorem line003part012 : (((successors 3).drop 12).take 1).all (planeSizes 3) = true := rfl
theorem line003part013 : (((successors 3).drop 13).take 1).all (planeSizes 3) = true := rfl
theorem line003part014 : (((successors 3).drop 14).take 1).all (planeSizes 3) = true := rfl
theorem line003part015 : (((successors 3).drop 15).take 1).all (planeSizes 3) = true := rfl
theorem line003part016 : (((successors 3).drop 16).take 1).all (planeSizes 3) = true := rfl
theorem line003part017 : (((successors 3).drop 17).take 1).all (planeSizes 3) = true := rfl
theorem line003part018 : (((successors 3).drop 18).take 1).all (planeSizes 3) = true := rfl
theorem line003part019 : (((successors 3).drop 19).take 1).all (planeSizes 3) = true := rfl
theorem line003part020 : (((successors 3).drop 20).take 1).all (planeSizes 3) = true := rfl
theorem line003part021 : (((successors 3).drop 21).take 1).all (planeSizes 3) = true := rfl
theorem line003part022 : (((successors 3).drop 22).take 1).all (planeSizes 3) = true := rfl
theorem line003part023 : (((successors 3).drop 23).take 1).all (planeSizes 3) = true := rfl
theorem line003part024 : (((successors 3).drop 24).take 1).all (planeSizes 3) = true := rfl
theorem line003part025 : (((successors 3).drop 25).take 1).all (planeSizes 3) = true := rfl
theorem line003part026 : (((successors 3).drop 26).take 1).all (planeSizes 3) = true := rfl
theorem line003part027 : (((successors 3).drop 27).take 1).all (planeSizes 3) = true := rfl
theorem line003part028 : (((successors 3).drop 28).take 1).all (planeSizes 3) = true := rfl
theorem line003part029 : (((successors 3).drop 29).take 1).all (planeSizes 3) = true := rfl
theorem line003part030 : (((successors 3).drop 30).take 1).all (planeSizes 3) = true := rfl
theorem line003part031 : (((successors 3).drop 31).take 1).all (planeSizes 3) = true := rfl
theorem line003part032 : (((successors 3).drop 32).take 1).all (planeSizes 3) = true := rfl
theorem line003part033 : (((successors 3).drop 33).take 1).all (planeSizes 3) = true := rfl
theorem line003part034 : (((successors 3).drop 34).take 1).all (planeSizes 3) = true := rfl
theorem line003part035 : (((successors 3).drop 35).take 1).all (planeSizes 3) = true := rfl
theorem line003part036 : (((successors 3).drop 36).take 1).all (planeSizes 3) = true := rfl
theorem line003part037 : (((successors 3).drop 37).take 1).all (planeSizes 3) = true := rfl
theorem line003part038 : (((successors 3).drop 38).take 1).all (planeSizes 3) = true := rfl
theorem line003part039 : (((successors 3).drop 39).take 1).all (planeSizes 3) = true := rfl
theorem line003part040 : (((successors 3).drop 40).take 1).all (planeSizes 3) = true := rfl
theorem line003part041 : (((successors 3).drop 41).take 1).all (planeSizes 3) = true := rfl
theorem line003part042 : (((successors 3).drop 42).take 1).all (planeSizes 3) = true := rfl
theorem line003part043 : (((successors 3).drop 43).take 1).all (planeSizes 3) = true := rfl
theorem line003part044 : (((successors 3).drop 44).take 1).all (planeSizes 3) = true := rfl
theorem line003part045 : (((successors 3).drop 45).take 1).all (planeSizes 3) = true := rfl
theorem line003part046 : (((successors 3).drop 46).take 1).all (planeSizes 3) = true := rfl
theorem line003part047 : (((successors 3).drop 47).take 1).all (planeSizes 3) = true := rfl
theorem line003part048 : (((successors 3).drop 48).take 1).all (planeSizes 3) = true := rfl
theorem line003part049 : (((successors 3).drop 49).take 1).all (planeSizes 3) = true := rfl
theorem line003part050 : (((successors 3).drop 50).take 1).all (planeSizes 3) = true := rfl
theorem line003part051 : (((successors 3).drop 51).take 1).all (planeSizes 3) = true := rfl
theorem line003part052 : (((successors 3).drop 52).take 1).all (planeSizes 3) = true := rfl
theorem line003part053 : (((successors 3).drop 53).take 1).all (planeSizes 3) = true := rfl
theorem line003part054 : (((successors 3).drop 54).take 1).all (planeSizes 3) = true := rfl
theorem line003part055 : (((successors 3).drop 55).take 1).all (planeSizes 3) = true := rfl
theorem line003part056 : (((successors 3).drop 56).take 1).all (planeSizes 3) = true := rfl
theorem line003part057 : (((successors 3).drop 57).take 1).all (planeSizes 3) = true := rfl
theorem line003part058 : (((successors 3).drop 58).take 1).all (planeSizes 3) = true := rfl
theorem line003part059 : (((successors 3).drop 59).take 1).all (planeSizes 3) = true := rfl
theorem line003part060 : (((successors 3).drop 60).take 1).all (planeSizes 3) = true := rfl
theorem line003part061 : (((successors 3).drop 61).take 1).all (planeSizes 3) = true := rfl
theorem line003part062 : (((successors 3).drop 62).take 1).all (planeSizes 3) = true := rfl
theorem line003part063 : (((successors 3).drop 63).take 1).all (planeSizes 3) = true := rfl
theorem line003part064 : (((successors 3).drop 64).take 1).all (planeSizes 3) = true := rfl
theorem line003part065 : (((successors 3).drop 65).take 1).all (planeSizes 3) = true := rfl
theorem line003part066 : (((successors 3).drop 66).take 1).all (planeSizes 3) = true := rfl
theorem line003part067 : (((successors 3).drop 67).take 1).all (planeSizes 3) = true := rfl
theorem line003part068 : (((successors 3).drop 68).take 1).all (planeSizes 3) = true := rfl
theorem line003part069 : (((successors 3).drop 69).take 1).all (planeSizes 3) = true := rfl
theorem line003part070 : (((successors 3).drop 70).take 1).all (planeSizes 3) = true := rfl
theorem line003part071 : (((successors 3).drop 71).take 1).all (planeSizes 3) = true := rfl
theorem line003part072 : (((successors 3).drop 72).take 1).all (planeSizes 3) = true := rfl
theorem line003part073 : (((successors 3).drop 73).take 1).all (planeSizes 3) = true := rfl
theorem line003part074 : (((successors 3).drop 74).take 1).all (planeSizes 3) = true := rfl
theorem line003part075 : (((successors 3).drop 75).take 1).all (planeSizes 3) = true := rfl
theorem line003part076 : (((successors 3).drop 76).take 1).all (planeSizes 3) = true := rfl
theorem line003part077 : (((successors 3).drop 77).take 1).all (planeSizes 3) = true := rfl
theorem line003part078 : (((successors 3).drop 78).take 1).all (planeSizes 3) = true := rfl
theorem line003part079 : (((successors 3).drop 79).take 1).all (planeSizes 3) = true := rfl
theorem line003part080 : (((successors 3).drop 80).take 1).all (planeSizes 3) = true := rfl
theorem line003part081 : (((successors 3).drop 81).take 1).all (planeSizes 3) = true := rfl
theorem line003part082 : (((successors 3).drop 82).take 1).all (planeSizes 3) = true := rfl
theorem line003part083 : (((successors 3).drop 83).take 1).all (planeSizes 3) = true := rfl
theorem line003part084 : (((successors 3).drop 84).take 1).all (planeSizes 3) = true := rfl
theorem line003part085 : (((successors 3).drop 85).take 1).all (planeSizes 3) = true := rfl
theorem line003part086 : (((successors 3).drop 86).take 1).all (planeSizes 3) = true := rfl
theorem line003part087 : (((successors 3).drop 87).take 1).all (planeSizes 3) = true := rfl
theorem line003part088 : (((successors 3).drop 88).take 1).all (planeSizes 3) = true := rfl
theorem line003part089 : (((successors 3).drop 89).take 1).all (planeSizes 3) = true := rfl
theorem line003part090 : (((successors 3).drop 90).take 1).all (planeSizes 3) = true := rfl
theorem line003part091 : (((successors 3).drop 91).take 1).all (planeSizes 3) = true := rfl
theorem line003part092 : (((successors 3).drop 92).take 1).all (planeSizes 3) = true := rfl
theorem line003part093 : (((successors 3).drop 93).take 1).all (planeSizes 3) = true := rfl
theorem line004part000 : (((successors 4).drop 0).take 1).all (planeSizes 4) = true := rfl
theorem line004part001 : (((successors 4).drop 1).take 1).all (planeSizes 4) = true := rfl
theorem line004part002 : (((successors 4).drop 2).take 1).all (planeSizes 4) = true := rfl
theorem line004part003 : (((successors 4).drop 3).take 1).all (planeSizes 4) = true := rfl
theorem line004part004 : (((successors 4).drop 4).take 1).all (planeSizes 4) = true := rfl
theorem line004part005 : (((successors 4).drop 5).take 1).all (planeSizes 4) = true := rfl
theorem line004part006 : (((successors 4).drop 6).take 1).all (planeSizes 4) = true := rfl
theorem line004part007 : (((successors 4).drop 7).take 1).all (planeSizes 4) = true := rfl
theorem line004part008 : (((successors 4).drop 8).take 1).all (planeSizes 4) = true := rfl
theorem line004part009 : (((successors 4).drop 9).take 1).all (planeSizes 4) = true := rfl
theorem line004part010 : (((successors 4).drop 10).take 1).all (planeSizes 4) = true := rfl
theorem line004part011 : (((successors 4).drop 11).take 1).all (planeSizes 4) = true := rfl
theorem line004part012 : (((successors 4).drop 12).take 1).all (planeSizes 4) = true := rfl
theorem line004part013 : (((successors 4).drop 13).take 1).all (planeSizes 4) = true := rfl
theorem line004part014 : (((successors 4).drop 14).take 1).all (planeSizes 4) = true := rfl
theorem line004part015 : (((successors 4).drop 15).take 1).all (planeSizes 4) = true := rfl
theorem line004part016 : (((successors 4).drop 16).take 1).all (planeSizes 4) = true := rfl
theorem line004part017 : (((successors 4).drop 17).take 1).all (planeSizes 4) = true := rfl
theorem line004part018 : (((successors 4).drop 18).take 1).all (planeSizes 4) = true := rfl
theorem line004part019 : (((successors 4).drop 19).take 1).all (planeSizes 4) = true := rfl
theorem line004part020 : (((successors 4).drop 20).take 1).all (planeSizes 4) = true := rfl
theorem line004part021 : (((successors 4).drop 21).take 1).all (planeSizes 4) = true := rfl
theorem line004part022 : (((successors 4).drop 22).take 1).all (planeSizes 4) = true := rfl
theorem line004part023 : (((successors 4).drop 23).take 1).all (planeSizes 4) = true := rfl
theorem line004part024 : (((successors 4).drop 24).take 1).all (planeSizes 4) = true := rfl
theorem line004part025 : (((successors 4).drop 25).take 1).all (planeSizes 4) = true := rfl
theorem line004part026 : (((successors 4).drop 26).take 1).all (planeSizes 4) = true := rfl
theorem line004part027 : (((successors 4).drop 27).take 1).all (planeSizes 4) = true := rfl
theorem line004part028 : (((successors 4).drop 28).take 1).all (planeSizes 4) = true := rfl
theorem line004part029 : (((successors 4).drop 29).take 1).all (planeSizes 4) = true := rfl
theorem line004part030 : (((successors 4).drop 30).take 1).all (planeSizes 4) = true := rfl
theorem line004part031 : (((successors 4).drop 31).take 1).all (planeSizes 4) = true := rfl
theorem line004part032 : (((successors 4).drop 32).take 1).all (planeSizes 4) = true := rfl
theorem line004part033 : (((successors 4).drop 33).take 1).all (planeSizes 4) = true := rfl
theorem line004part034 : (((successors 4).drop 34).take 1).all (planeSizes 4) = true := rfl
theorem line004part035 : (((successors 4).drop 35).take 1).all (planeSizes 4) = true := rfl
theorem line004part036 : (((successors 4).drop 36).take 1).all (planeSizes 4) = true := rfl
theorem line004part037 : (((successors 4).drop 37).take 1).all (planeSizes 4) = true := rfl
theorem line004part038 : (((successors 4).drop 38).take 1).all (planeSizes 4) = true := rfl
theorem line004part039 : (((successors 4).drop 39).take 1).all (planeSizes 4) = true := rfl
theorem line004part040 : (((successors 4).drop 40).take 1).all (planeSizes 4) = true := rfl
theorem line004part041 : (((successors 4).drop 41).take 1).all (planeSizes 4) = true := rfl
theorem line004part042 : (((successors 4).drop 42).take 1).all (planeSizes 4) = true := rfl
theorem line004part043 : (((successors 4).drop 43).take 1).all (planeSizes 4) = true := rfl
theorem line004part044 : (((successors 4).drop 44).take 1).all (planeSizes 4) = true := rfl
theorem line004part045 : (((successors 4).drop 45).take 1).all (planeSizes 4) = true := rfl
theorem line004part046 : (((successors 4).drop 46).take 1).all (planeSizes 4) = true := rfl
theorem line004part047 : (((successors 4).drop 47).take 1).all (planeSizes 4) = true := rfl
theorem line004part048 : (((successors 4).drop 48).take 1).all (planeSizes 4) = true := rfl
theorem line004part049 : (((successors 4).drop 49).take 1).all (planeSizes 4) = true := rfl
theorem line004part050 : (((successors 4).drop 50).take 1).all (planeSizes 4) = true := rfl
theorem line004part051 : (((successors 4).drop 51).take 1).all (planeSizes 4) = true := rfl
theorem line004part052 : (((successors 4).drop 52).take 1).all (planeSizes 4) = true := rfl
theorem line004part053 : (((successors 4).drop 53).take 1).all (planeSizes 4) = true := rfl
theorem line004part054 : (((successors 4).drop 54).take 1).all (planeSizes 4) = true := rfl
theorem line004part055 : (((successors 4).drop 55).take 1).all (planeSizes 4) = true := rfl
theorem line004part056 : (((successors 4).drop 56).take 1).all (planeSizes 4) = true := rfl
theorem line004part057 : (((successors 4).drop 57).take 1).all (planeSizes 4) = true := rfl
theorem line004part058 : (((successors 4).drop 58).take 1).all (planeSizes 4) = true := rfl
theorem line004part059 : (((successors 4).drop 59).take 1).all (planeSizes 4) = true := rfl
theorem line004part060 : (((successors 4).drop 60).take 1).all (planeSizes 4) = true := rfl
theorem line004part061 : (((successors 4).drop 61).take 1).all (planeSizes 4) = true := rfl
theorem line004part062 : (((successors 4).drop 62).take 1).all (planeSizes 4) = true := rfl
theorem line004part063 : (((successors 4).drop 63).take 1).all (planeSizes 4) = true := rfl
theorem line004part064 : (((successors 4).drop 64).take 1).all (planeSizes 4) = true := rfl
theorem line004part065 : (((successors 4).drop 65).take 1).all (planeSizes 4) = true := rfl
theorem line004part066 : (((successors 4).drop 66).take 1).all (planeSizes 4) = true := rfl
theorem line004part067 : (((successors 4).drop 67).take 1).all (planeSizes 4) = true := rfl
theorem line004part068 : (((successors 4).drop 68).take 1).all (planeSizes 4) = true := rfl
theorem line004part069 : (((successors 4).drop 69).take 1).all (planeSizes 4) = true := rfl
theorem line005part000 : (((successors 5).drop 0).take 1).all (planeSizes 5) = true := rfl
theorem line005part001 : (((successors 5).drop 1).take 1).all (planeSizes 5) = true := rfl
theorem line005part002 : (((successors 5).drop 2).take 1).all (planeSizes 5) = true := rfl
theorem line005part003 : (((successors 5).drop 3).take 1).all (planeSizes 5) = true := rfl
theorem line005part004 : (((successors 5).drop 4).take 1).all (planeSizes 5) = true := rfl
theorem line005part005 : (((successors 5).drop 5).take 1).all (planeSizes 5) = true := rfl
theorem line005part006 : (((successors 5).drop 6).take 1).all (planeSizes 5) = true := rfl
theorem line005part007 : (((successors 5).drop 7).take 1).all (planeSizes 5) = true := rfl
theorem line005part008 : (((successors 5).drop 8).take 1).all (planeSizes 5) = true := rfl
theorem line005part009 : (((successors 5).drop 9).take 1).all (planeSizes 5) = true := rfl
theorem line005part010 : (((successors 5).drop 10).take 1).all (planeSizes 5) = true := rfl
theorem line005part011 : (((successors 5).drop 11).take 1).all (planeSizes 5) = true := rfl
theorem line005part012 : (((successors 5).drop 12).take 1).all (planeSizes 5) = true := rfl
theorem line005part013 : (((successors 5).drop 13).take 1).all (planeSizes 5) = true := rfl
theorem line005part014 : (((successors 5).drop 14).take 1).all (planeSizes 5) = true := rfl
theorem line005part015 : (((successors 5).drop 15).take 1).all (planeSizes 5) = true := rfl
theorem line005part016 : (((successors 5).drop 16).take 1).all (planeSizes 5) = true := rfl
theorem line005part017 : (((successors 5).drop 17).take 1).all (planeSizes 5) = true := rfl
theorem line005part018 : (((successors 5).drop 18).take 1).all (planeSizes 5) = true := rfl
theorem line005part019 : (((successors 5).drop 19).take 1).all (planeSizes 5) = true := rfl
theorem line005part020 : (((successors 5).drop 20).take 1).all (planeSizes 5) = true := rfl
theorem line005part021 : (((successors 5).drop 21).take 1).all (planeSizes 5) = true := rfl
theorem line005part022 : (((successors 5).drop 22).take 1).all (planeSizes 5) = true := rfl
theorem line005part023 : (((successors 5).drop 23).take 1).all (planeSizes 5) = true := rfl
theorem line005part024 : (((successors 5).drop 24).take 1).all (planeSizes 5) = true := rfl
theorem line005part025 : (((successors 5).drop 25).take 1).all (planeSizes 5) = true := rfl
theorem line005part026 : (((successors 5).drop 26).take 1).all (planeSizes 5) = true := rfl
theorem line005part027 : (((successors 5).drop 27).take 1).all (planeSizes 5) = true := rfl
theorem line005part028 : (((successors 5).drop 28).take 1).all (planeSizes 5) = true := rfl
theorem line005part029 : (((successors 5).drop 29).take 1).all (planeSizes 5) = true := rfl
theorem line005part030 : (((successors 5).drop 30).take 1).all (planeSizes 5) = true := rfl
theorem line005part031 : (((successors 5).drop 31).take 1).all (planeSizes 5) = true := rfl
theorem line005part032 : (((successors 5).drop 32).take 1).all (planeSizes 5) = true := rfl
theorem line005part033 : (((successors 5).drop 33).take 1).all (planeSizes 5) = true := rfl
theorem line005part034 : (((successors 5).drop 34).take 1).all (planeSizes 5) = true := rfl
theorem line005part035 : (((successors 5).drop 35).take 1).all (planeSizes 5) = true := rfl
theorem line005part036 : (((successors 5).drop 36).take 1).all (planeSizes 5) = true := rfl
theorem line005part037 : (((successors 5).drop 37).take 1).all (planeSizes 5) = true := rfl
theorem line005part038 : (((successors 5).drop 38).take 1).all (planeSizes 5) = true := rfl
theorem line005part039 : (((successors 5).drop 39).take 1).all (planeSizes 5) = true := rfl
theorem line005part040 : (((successors 5).drop 40).take 1).all (planeSizes 5) = true := rfl
theorem line005part041 : (((successors 5).drop 41).take 1).all (planeSizes 5) = true := rfl
theorem line005part042 : (((successors 5).drop 42).take 1).all (planeSizes 5) = true := rfl
theorem line005part043 : (((successors 5).drop 43).take 1).all (planeSizes 5) = true := rfl
theorem line005part044 : (((successors 5).drop 44).take 1).all (planeSizes 5) = true := rfl
theorem line005part045 : (((successors 5).drop 45).take 1).all (planeSizes 5) = true := rfl
theorem line005part046 : (((successors 5).drop 46).take 1).all (planeSizes 5) = true := rfl
theorem line005part047 : (((successors 5).drop 47).take 1).all (planeSizes 5) = true := rfl
theorem line005part048 : (((successors 5).drop 48).take 1).all (planeSizes 5) = true := rfl
theorem line005part049 : (((successors 5).drop 49).take 1).all (planeSizes 5) = true := rfl
theorem line005part050 : (((successors 5).drop 50).take 1).all (planeSizes 5) = true := rfl
theorem line005part051 : (((successors 5).drop 51).take 1).all (planeSizes 5) = true := rfl
theorem line005part052 : (((successors 5).drop 52).take 1).all (planeSizes 5) = true := rfl
theorem line005part053 : (((successors 5).drop 53).take 1).all (planeSizes 5) = true := rfl
theorem line005part054 : (((successors 5).drop 54).take 1).all (planeSizes 5) = true := rfl
theorem line006part000 : (((successors 6).drop 0).take 1).all (planeSizes 6) = true := rfl
theorem line006part001 : (((successors 6).drop 1).take 1).all (planeSizes 6) = true := rfl
theorem line006part002 : (((successors 6).drop 2).take 1).all (planeSizes 6) = true := rfl
theorem line006part003 : (((successors 6).drop 3).take 1).all (planeSizes 6) = true := rfl
theorem line006part004 : (((successors 6).drop 4).take 1).all (planeSizes 6) = true := rfl
theorem line006part005 : (((successors 6).drop 5).take 1).all (planeSizes 6) = true := rfl
theorem line006part006 : (((successors 6).drop 6).take 1).all (planeSizes 6) = true := rfl
theorem line006part007 : (((successors 6).drop 7).take 1).all (planeSizes 6) = true := rfl
theorem line006part008 : (((successors 6).drop 8).take 1).all (planeSizes 6) = true := rfl
theorem line006part009 : (((successors 6).drop 9).take 1).all (planeSizes 6) = true := rfl
theorem line006part010 : (((successors 6).drop 10).take 1).all (planeSizes 6) = true := rfl
theorem line006part011 : (((successors 6).drop 11).take 1).all (planeSizes 6) = true := rfl
theorem line006part012 : (((successors 6).drop 12).take 1).all (planeSizes 6) = true := rfl
theorem line006part013 : (((successors 6).drop 13).take 1).all (planeSizes 6) = true := rfl
theorem line006part014 : (((successors 6).drop 14).take 1).all (planeSizes 6) = true := rfl
theorem line006part015 : (((successors 6).drop 15).take 1).all (planeSizes 6) = true := rfl
theorem line006part016 : (((successors 6).drop 16).take 1).all (planeSizes 6) = true := rfl
theorem line006part017 : (((successors 6).drop 17).take 1).all (planeSizes 6) = true := rfl
theorem line006part018 : (((successors 6).drop 18).take 1).all (planeSizes 6) = true := rfl
theorem line006part019 : (((successors 6).drop 19).take 1).all (planeSizes 6) = true := rfl
theorem line006part020 : (((successors 6).drop 20).take 1).all (planeSizes 6) = true := rfl
theorem line006part021 : (((successors 6).drop 21).take 1).all (planeSizes 6) = true := rfl
theorem line006part022 : (((successors 6).drop 22).take 1).all (planeSizes 6) = true := rfl
theorem line006part023 : (((successors 6).drop 23).take 1).all (planeSizes 6) = true := rfl
theorem line006part024 : (((successors 6).drop 24).take 1).all (planeSizes 6) = true := rfl
theorem line006part025 : (((successors 6).drop 25).take 1).all (planeSizes 6) = true := rfl
theorem line006part026 : (((successors 6).drop 26).take 1).all (planeSizes 6) = true := rfl
theorem line006part027 : (((successors 6).drop 27).take 1).all (planeSizes 6) = true := rfl
theorem line006part028 : (((successors 6).drop 28).take 1).all (planeSizes 6) = true := rfl
theorem line006part029 : (((successors 6).drop 29).take 1).all (planeSizes 6) = true := rfl
theorem line006part030 : (((successors 6).drop 30).take 1).all (planeSizes 6) = true := rfl
theorem line006part031 : (((successors 6).drop 31).take 1).all (planeSizes 6) = true := rfl
theorem line006part032 : (((successors 6).drop 32).take 1).all (planeSizes 6) = true := rfl
theorem line006part033 : (((successors 6).drop 33).take 1).all (planeSizes 6) = true := rfl
theorem line006part034 : (((successors 6).drop 34).take 1).all (planeSizes 6) = true := rfl
theorem line006part035 : (((successors 6).drop 35).take 1).all (planeSizes 6) = true := rfl
theorem line006part036 : (((successors 6).drop 36).take 1).all (planeSizes 6) = true := rfl
theorem line006part037 : (((successors 6).drop 37).take 1).all (planeSizes 6) = true := rfl
theorem line006part038 : (((successors 6).drop 38).take 1).all (planeSizes 6) = true := rfl
theorem line006part039 : (((successors 6).drop 39).take 1).all (planeSizes 6) = true := rfl
theorem line006part040 : (((successors 6).drop 40).take 1).all (planeSizes 6) = true := rfl
theorem line006part041 : (((successors 6).drop 41).take 1).all (planeSizes 6) = true := rfl
theorem line006part042 : (((successors 6).drop 42).take 1).all (planeSizes 6) = true := rfl
theorem line006part043 : (((successors 6).drop 43).take 1).all (planeSizes 6) = true := rfl
theorem line006part044 : (((successors 6).drop 44).take 1).all (planeSizes 6) = true := rfl
theorem line006part045 : (((successors 6).drop 45).take 1).all (planeSizes 6) = true := rfl
theorem line006part046 : (((successors 6).drop 46).take 1).all (planeSizes 6) = true := rfl
theorem line006part047 : (((successors 6).drop 47).take 1).all (planeSizes 6) = true := rfl
theorem line006part048 : (((successors 6).drop 48).take 1).all (planeSizes 6) = true := rfl
theorem line006part049 : (((successors 6).drop 49).take 1).all (planeSizes 6) = true := rfl
theorem line006part050 : (((successors 6).drop 50).take 1).all (planeSizes 6) = true := rfl
theorem line006part051 : (((successors 6).drop 51).take 1).all (planeSizes 6) = true := rfl
theorem line006part052 : (((successors 6).drop 52).take 1).all (planeSizes 6) = true := rfl
theorem line006part053 : (((successors 6).drop 53).take 1).all (planeSizes 6) = true := rfl
theorem line006part054 : (((successors 6).drop 54).take 1).all (planeSizes 6) = true := rfl
theorem line006part055 : (((successors 6).drop 55).take 1).all (planeSizes 6) = true := rfl
theorem line006part056 : (((successors 6).drop 56).take 1).all (planeSizes 6) = true := rfl
theorem line006part057 : (((successors 6).drop 57).take 1).all (planeSizes 6) = true := rfl
theorem line006part058 : (((successors 6).drop 58).take 1).all (planeSizes 6) = true := rfl
theorem line006part059 : (((successors 6).drop 59).take 1).all (planeSizes 6) = true := rfl
theorem line006part060 : (((successors 6).drop 60).take 1).all (planeSizes 6) = true := rfl
theorem line006part061 : (((successors 6).drop 61).take 1).all (planeSizes 6) = true := rfl
theorem line006part062 : (((successors 6).drop 62).take 1).all (planeSizes 6) = true := rfl
theorem line006part063 : (((successors 6).drop 63).take 1).all (planeSizes 6) = true := rfl
theorem line006part064 : (((successors 6).drop 64).take 1).all (planeSizes 6) = true := rfl
theorem line006part065 : (((successors 6).drop 65).take 1).all (planeSizes 6) = true := rfl
theorem line006part066 : (((successors 6).drop 66).take 1).all (planeSizes 6) = true := rfl
theorem line006part067 : (((successors 6).drop 67).take 1).all (planeSizes 6) = true := rfl
theorem line006part068 : (((successors 6).drop 68).take 1).all (planeSizes 6) = true := rfl
theorem line006part069 : (((successors 6).drop 69).take 1).all (planeSizes 6) = true := rfl
theorem line006part070 : (((successors 6).drop 70).take 1).all (planeSizes 6) = true := rfl
theorem line006part071 : (((successors 6).drop 71).take 1).all (planeSizes 6) = true := rfl
theorem line006part072 : (((successors 6).drop 72).take 1).all (planeSizes 6) = true := rfl
theorem line006part073 : (((successors 6).drop 73).take 1).all (planeSizes 6) = true := rfl
theorem line006part074 : (((successors 6).drop 74).take 1).all (planeSizes 6) = true := rfl
theorem line006part075 : (((successors 6).drop 75).take 1).all (planeSizes 6) = true := rfl
theorem line006part076 : (((successors 6).drop 76).take 1).all (planeSizes 6) = true := rfl
theorem line006part077 : (((successors 6).drop 77).take 1).all (planeSizes 6) = true := rfl
theorem line006part078 : (((successors 6).drop 78).take 1).all (planeSizes 6) = true := rfl
theorem line006part079 : (((successors 6).drop 79).take 1).all (planeSizes 6) = true := rfl
theorem line006part080 : (((successors 6).drop 80).take 1).all (planeSizes 6) = true := rfl
theorem line006part081 : (((successors 6).drop 81).take 1).all (planeSizes 6) = true := rfl
theorem line006part082 : (((successors 6).drop 82).take 1).all (planeSizes 6) = true := rfl
theorem line006part083 : (((successors 6).drop 83).take 1).all (planeSizes 6) = true := rfl
theorem line006part084 : (((successors 6).drop 84).take 1).all (planeSizes 6) = true := rfl
theorem line006part085 : (((successors 6).drop 85).take 1).all (planeSizes 6) = true := rfl
theorem line006part086 : (((successors 6).drop 86).take 1).all (planeSizes 6) = true := rfl
theorem line006part087 : (((successors 6).drop 87).take 1).all (planeSizes 6) = true := rfl
theorem line006part088 : (((successors 6).drop 88).take 1).all (planeSizes 6) = true := rfl
theorem line006part089 : (((successors 6).drop 89).take 1).all (planeSizes 6) = true := rfl
theorem line006part090 : (((successors 6).drop 90).take 1).all (planeSizes 6) = true := rfl
theorem line006part091 : (((successors 6).drop 91).take 1).all (planeSizes 6) = true := rfl
theorem line007part000 : (((successors 7).drop 0).take 3).all (planeSizes 7) = true := rfl
theorem line007part003 : (((successors 7).drop 3).take 3).all (planeSizes 7) = true := rfl
theorem line007part006 : (((successors 7).drop 6).take 3).all (planeSizes 7) = true := rfl
theorem line007part009 : (((successors 7).drop 9).take 3).all (planeSizes 7) = true := rfl
theorem line007part012 : (((successors 7).drop 12).take 3).all (planeSizes 7) = true := rfl
theorem line007part015 : (((successors 7).drop 15).take 3).all (planeSizes 7) = true := rfl
theorem line007part018 : (((successors 7).drop 18).take 3).all (planeSizes 7) = true := rfl
theorem line007part021 : (((successors 7).drop 21).take 3).all (planeSizes 7) = true := rfl
theorem line007part024 : (((successors 7).drop 24).take 3).all (planeSizes 7) = true := rfl
theorem line007part027 : (((successors 7).drop 27).take 3).all (planeSizes 7) = true := rfl
theorem line007part030 : (((successors 7).drop 30).take 3).all (planeSizes 7) = true := rfl
theorem line007part033 : (((successors 7).drop 33).take 3).all (planeSizes 7) = true := rfl
theorem line007part036 : (((successors 7).drop 36).take 3).all (planeSizes 7) = true := rfl
theorem line008part000 : (((successors 8).drop 0).take 3).all (planeSizes 8) = true := rfl
theorem line008part003 : (((successors 8).drop 3).take 3).all (planeSizes 8) = true := rfl
theorem line008part006 : (((successors 8).drop 6).take 3).all (planeSizes 8) = true := rfl
theorem line008part009 : (((successors 8).drop 9).take 3).all (planeSizes 8) = true := rfl
theorem line008part012 : (((successors 8).drop 12).take 3).all (planeSizes 8) = true := rfl
theorem line008part015 : (((successors 8).drop 15).take 3).all (planeSizes 8) = true := rfl
theorem line008part018 : (((successors 8).drop 18).take 3).all (planeSizes 8) = true := rfl
theorem line008part021 : (((successors 8).drop 21).take 3).all (planeSizes 8) = true := rfl
theorem line008part024 : (((successors 8).drop 24).take 3).all (planeSizes 8) = true := rfl
theorem line008part027 : (((successors 8).drop 27).take 3).all (planeSizes 8) = true := rfl
theorem line008part030 : (((successors 8).drop 30).take 3).all (planeSizes 8) = true := rfl
theorem line008part033 : (((successors 8).drop 33).take 3).all (planeSizes 8) = true := rfl
theorem line009part000 : (((successors 9).drop 0).take 3).all (planeSizes 9) = true := rfl
theorem line009part003 : (((successors 9).drop 3).take 3).all (planeSizes 9) = true := rfl
theorem line009part006 : (((successors 9).drop 6).take 3).all (planeSizes 9) = true := rfl
theorem line009part009 : (((successors 9).drop 9).take 3).all (planeSizes 9) = true := rfl
theorem line009part012 : (((successors 9).drop 12).take 3).all (planeSizes 9) = true := rfl
theorem line009part015 : (((successors 9).drop 15).take 3).all (planeSizes 9) = true := rfl
theorem line009part018 : (((successors 9).drop 18).take 3).all (planeSizes 9) = true := rfl
theorem line009part021 : (((successors 9).drop 21).take 3).all (planeSizes 9) = true := rfl
theorem line009part024 : (((successors 9).drop 24).take 3).all (planeSizes 9) = true := rfl
theorem line009part027 : (((successors 9).drop 27).take 3).all (planeSizes 9) = true := rfl
theorem line010part000 : (((successors 10).drop 0).take 3).all (planeSizes 10) = true := rfl
theorem line010part003 : (((successors 10).drop 3).take 3).all (planeSizes 10) = true := rfl
theorem line010part006 : (((successors 10).drop 6).take 3).all (planeSizes 10) = true := rfl
theorem line010part009 : (((successors 10).drop 9).take 3).all (planeSizes 10) = true := rfl
theorem line010part012 : (((successors 10).drop 12).take 3).all (planeSizes 10) = true := rfl
theorem line010part015 : (((successors 10).drop 15).take 3).all (planeSizes 10) = true := rfl
theorem line010part018 : (((successors 10).drop 18).take 3).all (planeSizes 10) = true := rfl
theorem line010part021 : (((successors 10).drop 21).take 3).all (planeSizes 10) = true := rfl
theorem line010part024 : (((successors 10).drop 24).take 3).all (planeSizes 10) = true := rfl
theorem line010part027 : (((successors 10).drop 27).take 3).all (planeSizes 10) = true := rfl
theorem line010part030 : (((successors 10).drop 30).take 3).all (planeSizes 10) = true := rfl
theorem line010part033 : (((successors 10).drop 33).take 3).all (planeSizes 10) = true := rfl
theorem line010part036 : (((successors 10).drop 36).take 3).all (planeSizes 10) = true := rfl
theorem line010part039 : (((successors 10).drop 39).take 3).all (planeSizes 10) = true := rfl
theorem line010part042 : (((successors 10).drop 42).take 3).all (planeSizes 10) = true := rfl
theorem line010part045 : (((successors 10).drop 45).take 3).all (planeSizes 10) = true := rfl
theorem line010part048 : (((successors 10).drop 48).take 3).all (planeSizes 10) = true := rfl
theorem line010part051 : (((successors 10).drop 51).take 3).all (planeSizes 10) = true := rfl
theorem line011part000 : (((successors 11).drop 0).take 3).all (planeSizes 11) = true := rfl
theorem line011part003 : (((successors 11).drop 3).take 3).all (planeSizes 11) = true := rfl
theorem line011part006 : (((successors 11).drop 6).take 3).all (planeSizes 11) = true := rfl
theorem line011part009 : (((successors 11).drop 9).take 3).all (planeSizes 11) = true := rfl
theorem line011part012 : (((successors 11).drop 12).take 3).all (planeSizes 11) = true := rfl
theorem line011part015 : (((successors 11).drop 15).take 3).all (planeSizes 11) = true := rfl
theorem line011part018 : (((successors 11).drop 18).take 3).all (planeSizes 11) = true := rfl
theorem line011part021 : (((successors 11).drop 21).take 3).all (planeSizes 11) = true := rfl
theorem line011part024 : (((successors 11).drop 24).take 3).all (planeSizes 11) = true := rfl
theorem line012part000 : (((successors 12).drop 0).take 3).all (planeSizes 12) = true := rfl
theorem line012part003 : (((successors 12).drop 3).take 3).all (planeSizes 12) = true := rfl
theorem line012part006 : (((successors 12).drop 6).take 3).all (planeSizes 12) = true := rfl
theorem line012part009 : (((successors 12).drop 9).take 3).all (planeSizes 12) = true := rfl
theorem line012part012 : (((successors 12).drop 12).take 3).all (planeSizes 12) = true := rfl
theorem line012part015 : (((successors 12).drop 15).take 3).all (planeSizes 12) = true := rfl
theorem line012part018 : (((successors 12).drop 18).take 3).all (planeSizes 12) = true := rfl
theorem line012part021 : (((successors 12).drop 21).take 3).all (planeSizes 12) = true := rfl
theorem line012part024 : (((successors 12).drop 24).take 3).all (planeSizes 12) = true := rfl
theorem line012part027 : (((successors 12).drop 27).take 3).all (planeSizes 12) = true := rfl
theorem line012part030 : (((successors 12).drop 30).take 3).all (planeSizes 12) = true := rfl
theorem line012part033 : (((successors 12).drop 33).take 3).all (planeSizes 12) = true := rfl
theorem line012part036 : (((successors 12).drop 36).take 3).all (planeSizes 12) = true := rfl
theorem line012part039 : (((successors 12).drop 39).take 3).all (planeSizes 12) = true := rfl
theorem line012part042 : (((successors 12).drop 42).take 3).all (planeSizes 12) = true := rfl
theorem line013 : check 13 = true := rfl
theorem line014 : check 14 = true := rfl
theorem line015 : check 15 = true := rfl
theorem line016 : check 16 = true := rfl
theorem line017 : check 17 = true := rfl
theorem line018 : check 18 = true := rfl
theorem line019 : check 19 = true := rfl
theorem line020 : check 20 = true := rfl
theorem line021 : check 21 = true := rfl
theorem line022 : check 22 = true := rfl
theorem line023 : check 23 = true := rfl
theorem line024 : check 24 = true := rfl
theorem line025 : check 25 = true := rfl
theorem line026 : check 26 = true := rfl
theorem line027 : check 27 = true := rfl
theorem line028 : check 28 = true := rfl
theorem line029 : check 29 = true := rfl
theorem line030 : check 30 = true := rfl
theorem line031 : check 31 = true := rfl
theorem line032 : check 32 = true := rfl
theorem line033 : check 33 = true := rfl
theorem line034 : check 34 = true := rfl
theorem line035 : check 35 = true := rfl
theorem line036 : check 36 = true := rfl
theorem line037 : check 37 = true := rfl
theorem line038 : check 38 = true := rfl
theorem line039 : check 39 = true := rfl
theorem line040 : check 40 = true := rfl
theorem line041 : check 41 = true := rfl
theorem line042 : check 42 = true := rfl
theorem line043 : check 43 = true := rfl
theorem line044 : check 44 = true := rfl
theorem line045 : check 45 = true := rfl
theorem line046 : check 46 = true := rfl
theorem line047 : check 47 = true := rfl
theorem line048 : check 48 = true := rfl
theorem line049 : check 49 = true := rfl
theorem line050 : check 50 = true := rfl
theorem line051 : check 51 = true := rfl
theorem line052 : check 52 = true := rfl
theorem line053 : check 53 = true := rfl
theorem line054 : check 54 = true := rfl
theorem line055 : check 55 = true := rfl
theorem line056 : check 56 = true := rfl
theorem line057 : check 57 = true := rfl
theorem line058 : check 58 = true := rfl
theorem line059 : check 59 = true := rfl
theorem line060 : check 60 = true := rfl
theorem line061 : check 61 = true := rfl
theorem line062 : check 62 = true := rfl
theorem line063 : check 63 = true := rfl
theorem line064 : check 64 = true := rfl
theorem line065 : check 65 = true := rfl
theorem line066 : check 66 = true := rfl
theorem line067 : check 67 = true := rfl
theorem line068 : check 68 = true := rfl
theorem line069 : check 69 = true := rfl
theorem line070 : check 70 = true := rfl
theorem line071 : check 71 = true := rfl
theorem line072 : check 72 = true := rfl
theorem line073 : check 73 = true := rfl
theorem line074 : check 74 = true := rfl
theorem line075 : check 75 = true := rfl
theorem line076 : check 76 = true := rfl
theorem line077 : check 77 = true := rfl
theorem line078 : check 78 = true := rfl
theorem line079 : check 79 = true := rfl
theorem line080 : check 80 = true := rfl
theorem line081 : check 81 = true := rfl
theorem line082 : check 82 = true := rfl
theorem line083 : check 83 = true := rfl
theorem line084 : check 84 = true := rfl
theorem line085 : check 85 = true := rfl
theorem line086 : check 86 = true := rfl
theorem line087 : check 87 = true := rfl
theorem line088 : check 88 = true := rfl
theorem line089 : check 89 = true := rfl
theorem line090 : check 90 = true := rfl
theorem line091 : check 91 = true := rfl
theorem line092 : check 92 = true := rfl
theorem line093 : check 93 = true := rfl
theorem line094 : check 94 = true := rfl
theorem line095 : check 95 = true := rfl
theorem line096 : check 96 = true := rfl
theorem line097 : check 97 = true := rfl
theorem line098 : check 98 = true := rfl
theorem line099 : check 99 = true := rfl
theorem line100 : check 100 = true := rfl
theorem line101 : check 101 = true := rfl
theorem line102 : check 102 = true := rfl
theorem line103 : check 103 = true := rfl
theorem line104 : check 104 = true := rfl
theorem line105 : check 105 = true := rfl
theorem line106 : check 106 = true := rfl
theorem line107 : check 107 = true := rfl
theorem line108 : check 108 = true := rfl
theorem line109 : check 109 = true := rfl
theorem line110 : check 110 = true := rfl
theorem line111 : check 111 = true := rfl
theorem line112 : check 112 = true := rfl
theorem line113 : check 113 = true := rfl
theorem line114 : check 114 = true := rfl
theorem line115 : check 115 = true := rfl
theorem line116 : check 116 = true := rfl
theorem line117 : check 117 = true := rfl
theorem line118 : check 118 = true := rfl
theorem line119 : check 119 = true := rfl
theorem line120 : check 120 = true := rfl
theorem line121 : check 121 = true := rfl
theorem line122 : check 122 = true := rfl
theorem line123 : check 123 = true := rfl
theorem line124 : check 124 = true := rfl
theorem line125 : check 125 = true := rfl
theorem line126 : check 126 = true := rfl
theorem line127 : check 127 = true := rfl
theorem line128 : check 128 = true := rfl
theorem line129 : check 129 = true := rfl
theorem line130 : check 130 = true := rfl
theorem line131 : check 131 = true := rfl
theorem line132 : check 132 = true := rfl
theorem line133 : check 133 = true := rfl
theorem line134 : check 134 = true := rfl
theorem line135 : check 135 = true := rfl
theorem line136 : check 136 = true := rfl
theorem line137 : check 137 = true := rfl
theorem line138 : check 138 = true := rfl
theorem line139 : check 139 = true := rfl
theorem line140 : check 140 = true := rfl
theorem line141 : check 141 = true := rfl
theorem line142 : check 142 = true := rfl
theorem line143 : check 143 = true := rfl
theorem line144 : check 144 = true := rfl

end SmallProjectiveOrders.Checks

#print axioms SmallProjectiveOrders.negative136
#print axioms SmallProjectiveOrders.Checks.successorTable001
#print axioms SmallProjectiveOrders.Checks.successorTable004
#print axioms SmallProjectiveOrders.Checks.successorTable007
#print axioms SmallProjectiveOrders.Checks.successorTable010
#print axioms SmallProjectiveOrders.Checks.successorTable013
#print axioms SmallProjectiveOrders.Checks.successorTable016
#print axioms SmallProjectiveOrders.Checks.successorTable019
#print axioms SmallProjectiveOrders.Checks.successorTable022
#print axioms SmallProjectiveOrders.Checks.successorTable025
#print axioms SmallProjectiveOrders.Checks.successorTable028
#print axioms SmallProjectiveOrders.Checks.successorTable031
#print axioms SmallProjectiveOrders.Checks.successorTable034
#print axioms SmallProjectiveOrders.Checks.successorTable037
#print axioms SmallProjectiveOrders.Checks.successorTable040
#print axioms SmallProjectiveOrders.Checks.successorTable043
#print axioms SmallProjectiveOrders.Checks.successorTable046
#print axioms SmallProjectiveOrders.Checks.successorTable049
#print axioms SmallProjectiveOrders.Checks.successorTable052
#print axioms SmallProjectiveOrders.Checks.successorTable055
#print axioms SmallProjectiveOrders.Checks.successorTable058
#print axioms SmallProjectiveOrders.Checks.successorTable061
#print axioms SmallProjectiveOrders.Checks.successorTable064
#print axioms SmallProjectiveOrders.Checks.successorTable067
#print axioms SmallProjectiveOrders.Checks.successorTable070
#print axioms SmallProjectiveOrders.Checks.successorTable073
#print axioms SmallProjectiveOrders.Checks.successorTable076
#print axioms SmallProjectiveOrders.Checks.successorTable079
#print axioms SmallProjectiveOrders.Checks.successorTable082
#print axioms SmallProjectiveOrders.Checks.successorTable085
#print axioms SmallProjectiveOrders.Checks.successorTable088
#print axioms SmallProjectiveOrders.Checks.successorTable091
#print axioms SmallProjectiveOrders.Checks.successorTable094
#print axioms SmallProjectiveOrders.Checks.successorTable097
#print axioms SmallProjectiveOrders.Checks.successorTable100
#print axioms SmallProjectiveOrders.Checks.successorTable103
#print axioms SmallProjectiveOrders.Checks.successorTable106
#print axioms SmallProjectiveOrders.Checks.successorTable109
#print axioms SmallProjectiveOrders.Checks.successorTable112
#print axioms SmallProjectiveOrders.Checks.successorTable115
#print axioms SmallProjectiveOrders.Checks.successorTable118
#print axioms SmallProjectiveOrders.Checks.successorTable121
#print axioms SmallProjectiveOrders.Checks.successorTable124
#print axioms SmallProjectiveOrders.Checks.successorTable127
#print axioms SmallProjectiveOrders.Checks.successorTable130
#print axioms SmallProjectiveOrders.Checks.successorTable133
#print axioms SmallProjectiveOrders.Checks.successorTable136
#print axioms SmallProjectiveOrders.Checks.successorTable139
#print axioms SmallProjectiveOrders.Checks.successorTable142
#print axioms SmallProjectiveOrders.Checks.line003part000
#print axioms SmallProjectiveOrders.Checks.line003part001
#print axioms SmallProjectiveOrders.Checks.line003part002
#print axioms SmallProjectiveOrders.Checks.line003part003
#print axioms SmallProjectiveOrders.Checks.line003part004
#print axioms SmallProjectiveOrders.Checks.line003part005
#print axioms SmallProjectiveOrders.Checks.line003part006
#print axioms SmallProjectiveOrders.Checks.line003part007
#print axioms SmallProjectiveOrders.Checks.line003part008
#print axioms SmallProjectiveOrders.Checks.line003part009
#print axioms SmallProjectiveOrders.Checks.line003part010
#print axioms SmallProjectiveOrders.Checks.line003part011
#print axioms SmallProjectiveOrders.Checks.line003part012
#print axioms SmallProjectiveOrders.Checks.line003part013
#print axioms SmallProjectiveOrders.Checks.line003part014
#print axioms SmallProjectiveOrders.Checks.line003part015
#print axioms SmallProjectiveOrders.Checks.line003part016
#print axioms SmallProjectiveOrders.Checks.line003part017
#print axioms SmallProjectiveOrders.Checks.line003part018
#print axioms SmallProjectiveOrders.Checks.line003part019
#print axioms SmallProjectiveOrders.Checks.line003part020
#print axioms SmallProjectiveOrders.Checks.line003part021
#print axioms SmallProjectiveOrders.Checks.line003part022
#print axioms SmallProjectiveOrders.Checks.line003part023
#print axioms SmallProjectiveOrders.Checks.line003part024
#print axioms SmallProjectiveOrders.Checks.line003part025
#print axioms SmallProjectiveOrders.Checks.line003part026
#print axioms SmallProjectiveOrders.Checks.line003part027
#print axioms SmallProjectiveOrders.Checks.line003part028
#print axioms SmallProjectiveOrders.Checks.line003part029
#print axioms SmallProjectiveOrders.Checks.line003part030
#print axioms SmallProjectiveOrders.Checks.line003part031
#print axioms SmallProjectiveOrders.Checks.line003part032
#print axioms SmallProjectiveOrders.Checks.line003part033
#print axioms SmallProjectiveOrders.Checks.line003part034
#print axioms SmallProjectiveOrders.Checks.line003part035
#print axioms SmallProjectiveOrders.Checks.line003part036
#print axioms SmallProjectiveOrders.Checks.line003part037
#print axioms SmallProjectiveOrders.Checks.line003part038
#print axioms SmallProjectiveOrders.Checks.line003part039
#print axioms SmallProjectiveOrders.Checks.line003part040
#print axioms SmallProjectiveOrders.Checks.line003part041
#print axioms SmallProjectiveOrders.Checks.line003part042
#print axioms SmallProjectiveOrders.Checks.line003part043
#print axioms SmallProjectiveOrders.Checks.line003part044
#print axioms SmallProjectiveOrders.Checks.line003part045
#print axioms SmallProjectiveOrders.Checks.line003part046
#print axioms SmallProjectiveOrders.Checks.line003part047
#print axioms SmallProjectiveOrders.Checks.line003part048
#print axioms SmallProjectiveOrders.Checks.line003part049
#print axioms SmallProjectiveOrders.Checks.line003part050
#print axioms SmallProjectiveOrders.Checks.line003part051
#print axioms SmallProjectiveOrders.Checks.line003part052
#print axioms SmallProjectiveOrders.Checks.line003part053
#print axioms SmallProjectiveOrders.Checks.line003part054
#print axioms SmallProjectiveOrders.Checks.line003part055
#print axioms SmallProjectiveOrders.Checks.line003part056
#print axioms SmallProjectiveOrders.Checks.line003part057
#print axioms SmallProjectiveOrders.Checks.line003part058
#print axioms SmallProjectiveOrders.Checks.line003part059
#print axioms SmallProjectiveOrders.Checks.line003part060
#print axioms SmallProjectiveOrders.Checks.line003part061
#print axioms SmallProjectiveOrders.Checks.line003part062
#print axioms SmallProjectiveOrders.Checks.line003part063
#print axioms SmallProjectiveOrders.Checks.line003part064
#print axioms SmallProjectiveOrders.Checks.line003part065
#print axioms SmallProjectiveOrders.Checks.line003part066
#print axioms SmallProjectiveOrders.Checks.line003part067
#print axioms SmallProjectiveOrders.Checks.line003part068
#print axioms SmallProjectiveOrders.Checks.line003part069
#print axioms SmallProjectiveOrders.Checks.line003part070
#print axioms SmallProjectiveOrders.Checks.line003part071
#print axioms SmallProjectiveOrders.Checks.line003part072
#print axioms SmallProjectiveOrders.Checks.line003part073
#print axioms SmallProjectiveOrders.Checks.line003part074
#print axioms SmallProjectiveOrders.Checks.line003part075
#print axioms SmallProjectiveOrders.Checks.line003part076
#print axioms SmallProjectiveOrders.Checks.line003part077
#print axioms SmallProjectiveOrders.Checks.line003part078
#print axioms SmallProjectiveOrders.Checks.line003part079
#print axioms SmallProjectiveOrders.Checks.line003part080
#print axioms SmallProjectiveOrders.Checks.line003part081
#print axioms SmallProjectiveOrders.Checks.line003part082
#print axioms SmallProjectiveOrders.Checks.line003part083
#print axioms SmallProjectiveOrders.Checks.line003part084
#print axioms SmallProjectiveOrders.Checks.line003part085
#print axioms SmallProjectiveOrders.Checks.line003part086
#print axioms SmallProjectiveOrders.Checks.line003part087
#print axioms SmallProjectiveOrders.Checks.line003part088
#print axioms SmallProjectiveOrders.Checks.line003part089
#print axioms SmallProjectiveOrders.Checks.line003part090
#print axioms SmallProjectiveOrders.Checks.line003part091
#print axioms SmallProjectiveOrders.Checks.line003part092
#print axioms SmallProjectiveOrders.Checks.line003part093
#print axioms SmallProjectiveOrders.Checks.line004part000
#print axioms SmallProjectiveOrders.Checks.line004part001
#print axioms SmallProjectiveOrders.Checks.line004part002
#print axioms SmallProjectiveOrders.Checks.line004part003
#print axioms SmallProjectiveOrders.Checks.line004part004
#print axioms SmallProjectiveOrders.Checks.line004part005
#print axioms SmallProjectiveOrders.Checks.line004part006
#print axioms SmallProjectiveOrders.Checks.line004part007
#print axioms SmallProjectiveOrders.Checks.line004part008
#print axioms SmallProjectiveOrders.Checks.line004part009
#print axioms SmallProjectiveOrders.Checks.line004part010
#print axioms SmallProjectiveOrders.Checks.line004part011
#print axioms SmallProjectiveOrders.Checks.line004part012
#print axioms SmallProjectiveOrders.Checks.line004part013
#print axioms SmallProjectiveOrders.Checks.line004part014
#print axioms SmallProjectiveOrders.Checks.line004part015
#print axioms SmallProjectiveOrders.Checks.line004part016
#print axioms SmallProjectiveOrders.Checks.line004part017
#print axioms SmallProjectiveOrders.Checks.line004part018
#print axioms SmallProjectiveOrders.Checks.line004part019
#print axioms SmallProjectiveOrders.Checks.line004part020
#print axioms SmallProjectiveOrders.Checks.line004part021
#print axioms SmallProjectiveOrders.Checks.line004part022
#print axioms SmallProjectiveOrders.Checks.line004part023
#print axioms SmallProjectiveOrders.Checks.line004part024
#print axioms SmallProjectiveOrders.Checks.line004part025
#print axioms SmallProjectiveOrders.Checks.line004part026
#print axioms SmallProjectiveOrders.Checks.line004part027
#print axioms SmallProjectiveOrders.Checks.line004part028
#print axioms SmallProjectiveOrders.Checks.line004part029
#print axioms SmallProjectiveOrders.Checks.line004part030
#print axioms SmallProjectiveOrders.Checks.line004part031
#print axioms SmallProjectiveOrders.Checks.line004part032
#print axioms SmallProjectiveOrders.Checks.line004part033
#print axioms SmallProjectiveOrders.Checks.line004part034
#print axioms SmallProjectiveOrders.Checks.line004part035
#print axioms SmallProjectiveOrders.Checks.line004part036
#print axioms SmallProjectiveOrders.Checks.line004part037
#print axioms SmallProjectiveOrders.Checks.line004part038
#print axioms SmallProjectiveOrders.Checks.line004part039
#print axioms SmallProjectiveOrders.Checks.line004part040
#print axioms SmallProjectiveOrders.Checks.line004part041
#print axioms SmallProjectiveOrders.Checks.line004part042
#print axioms SmallProjectiveOrders.Checks.line004part043
#print axioms SmallProjectiveOrders.Checks.line004part044
#print axioms SmallProjectiveOrders.Checks.line004part045
#print axioms SmallProjectiveOrders.Checks.line004part046
#print axioms SmallProjectiveOrders.Checks.line004part047
#print axioms SmallProjectiveOrders.Checks.line004part048
#print axioms SmallProjectiveOrders.Checks.line004part049
#print axioms SmallProjectiveOrders.Checks.line004part050
#print axioms SmallProjectiveOrders.Checks.line004part051
#print axioms SmallProjectiveOrders.Checks.line004part052
#print axioms SmallProjectiveOrders.Checks.line004part053
#print axioms SmallProjectiveOrders.Checks.line004part054
#print axioms SmallProjectiveOrders.Checks.line004part055
#print axioms SmallProjectiveOrders.Checks.line004part056
#print axioms SmallProjectiveOrders.Checks.line004part057
#print axioms SmallProjectiveOrders.Checks.line004part058
#print axioms SmallProjectiveOrders.Checks.line004part059
#print axioms SmallProjectiveOrders.Checks.line004part060
#print axioms SmallProjectiveOrders.Checks.line004part061
#print axioms SmallProjectiveOrders.Checks.line004part062
#print axioms SmallProjectiveOrders.Checks.line004part063
#print axioms SmallProjectiveOrders.Checks.line004part064
#print axioms SmallProjectiveOrders.Checks.line004part065
#print axioms SmallProjectiveOrders.Checks.line004part066
#print axioms SmallProjectiveOrders.Checks.line004part067
#print axioms SmallProjectiveOrders.Checks.line004part068
#print axioms SmallProjectiveOrders.Checks.line004part069
#print axioms SmallProjectiveOrders.Checks.line005part000
#print axioms SmallProjectiveOrders.Checks.line005part001
#print axioms SmallProjectiveOrders.Checks.line005part002
#print axioms SmallProjectiveOrders.Checks.line005part003
#print axioms SmallProjectiveOrders.Checks.line005part004
#print axioms SmallProjectiveOrders.Checks.line005part005
#print axioms SmallProjectiveOrders.Checks.line005part006
#print axioms SmallProjectiveOrders.Checks.line005part007
#print axioms SmallProjectiveOrders.Checks.line005part008
#print axioms SmallProjectiveOrders.Checks.line005part009
#print axioms SmallProjectiveOrders.Checks.line005part010
#print axioms SmallProjectiveOrders.Checks.line005part011
#print axioms SmallProjectiveOrders.Checks.line005part012
#print axioms SmallProjectiveOrders.Checks.line005part013
#print axioms SmallProjectiveOrders.Checks.line005part014
#print axioms SmallProjectiveOrders.Checks.line005part015
#print axioms SmallProjectiveOrders.Checks.line005part016
#print axioms SmallProjectiveOrders.Checks.line005part017
#print axioms SmallProjectiveOrders.Checks.line005part018
#print axioms SmallProjectiveOrders.Checks.line005part019
#print axioms SmallProjectiveOrders.Checks.line005part020
#print axioms SmallProjectiveOrders.Checks.line005part021
#print axioms SmallProjectiveOrders.Checks.line005part022
#print axioms SmallProjectiveOrders.Checks.line005part023
#print axioms SmallProjectiveOrders.Checks.line005part024
#print axioms SmallProjectiveOrders.Checks.line005part025
#print axioms SmallProjectiveOrders.Checks.line005part026
#print axioms SmallProjectiveOrders.Checks.line005part027
#print axioms SmallProjectiveOrders.Checks.line005part028
#print axioms SmallProjectiveOrders.Checks.line005part029
#print axioms SmallProjectiveOrders.Checks.line005part030
#print axioms SmallProjectiveOrders.Checks.line005part031
#print axioms SmallProjectiveOrders.Checks.line005part032
#print axioms SmallProjectiveOrders.Checks.line005part033
#print axioms SmallProjectiveOrders.Checks.line005part034
#print axioms SmallProjectiveOrders.Checks.line005part035
#print axioms SmallProjectiveOrders.Checks.line005part036
#print axioms SmallProjectiveOrders.Checks.line005part037
#print axioms SmallProjectiveOrders.Checks.line005part038
#print axioms SmallProjectiveOrders.Checks.line005part039
#print axioms SmallProjectiveOrders.Checks.line005part040
#print axioms SmallProjectiveOrders.Checks.line005part041
#print axioms SmallProjectiveOrders.Checks.line005part042
#print axioms SmallProjectiveOrders.Checks.line005part043
#print axioms SmallProjectiveOrders.Checks.line005part044
#print axioms SmallProjectiveOrders.Checks.line005part045
#print axioms SmallProjectiveOrders.Checks.line005part046
#print axioms SmallProjectiveOrders.Checks.line005part047
#print axioms SmallProjectiveOrders.Checks.line005part048
#print axioms SmallProjectiveOrders.Checks.line005part049
#print axioms SmallProjectiveOrders.Checks.line005part050
#print axioms SmallProjectiveOrders.Checks.line005part051
#print axioms SmallProjectiveOrders.Checks.line005part052
#print axioms SmallProjectiveOrders.Checks.line005part053
#print axioms SmallProjectiveOrders.Checks.line005part054
#print axioms SmallProjectiveOrders.Checks.line006part000
#print axioms SmallProjectiveOrders.Checks.line006part001
#print axioms SmallProjectiveOrders.Checks.line006part002
#print axioms SmallProjectiveOrders.Checks.line006part003
#print axioms SmallProjectiveOrders.Checks.line006part004
#print axioms SmallProjectiveOrders.Checks.line006part005
#print axioms SmallProjectiveOrders.Checks.line006part006
#print axioms SmallProjectiveOrders.Checks.line006part007
#print axioms SmallProjectiveOrders.Checks.line006part008
#print axioms SmallProjectiveOrders.Checks.line006part009
#print axioms SmallProjectiveOrders.Checks.line006part010
#print axioms SmallProjectiveOrders.Checks.line006part011
#print axioms SmallProjectiveOrders.Checks.line006part012
#print axioms SmallProjectiveOrders.Checks.line006part013
#print axioms SmallProjectiveOrders.Checks.line006part014
#print axioms SmallProjectiveOrders.Checks.line006part015
#print axioms SmallProjectiveOrders.Checks.line006part016
#print axioms SmallProjectiveOrders.Checks.line006part017
#print axioms SmallProjectiveOrders.Checks.line006part018
#print axioms SmallProjectiveOrders.Checks.line006part019
#print axioms SmallProjectiveOrders.Checks.line006part020
#print axioms SmallProjectiveOrders.Checks.line006part021
#print axioms SmallProjectiveOrders.Checks.line006part022
#print axioms SmallProjectiveOrders.Checks.line006part023
#print axioms SmallProjectiveOrders.Checks.line006part024
#print axioms SmallProjectiveOrders.Checks.line006part025
#print axioms SmallProjectiveOrders.Checks.line006part026
#print axioms SmallProjectiveOrders.Checks.line006part027
#print axioms SmallProjectiveOrders.Checks.line006part028
#print axioms SmallProjectiveOrders.Checks.line006part029
#print axioms SmallProjectiveOrders.Checks.line006part030
#print axioms SmallProjectiveOrders.Checks.line006part031
#print axioms SmallProjectiveOrders.Checks.line006part032
#print axioms SmallProjectiveOrders.Checks.line006part033
#print axioms SmallProjectiveOrders.Checks.line006part034
#print axioms SmallProjectiveOrders.Checks.line006part035
#print axioms SmallProjectiveOrders.Checks.line006part036
#print axioms SmallProjectiveOrders.Checks.line006part037
#print axioms SmallProjectiveOrders.Checks.line006part038
#print axioms SmallProjectiveOrders.Checks.line006part039
#print axioms SmallProjectiveOrders.Checks.line006part040
#print axioms SmallProjectiveOrders.Checks.line006part041
#print axioms SmallProjectiveOrders.Checks.line006part042
#print axioms SmallProjectiveOrders.Checks.line006part043
#print axioms SmallProjectiveOrders.Checks.line006part044
#print axioms SmallProjectiveOrders.Checks.line006part045
#print axioms SmallProjectiveOrders.Checks.line006part046
#print axioms SmallProjectiveOrders.Checks.line006part047
#print axioms SmallProjectiveOrders.Checks.line006part048
#print axioms SmallProjectiveOrders.Checks.line006part049
#print axioms SmallProjectiveOrders.Checks.line006part050
#print axioms SmallProjectiveOrders.Checks.line006part051
#print axioms SmallProjectiveOrders.Checks.line006part052
#print axioms SmallProjectiveOrders.Checks.line006part053
#print axioms SmallProjectiveOrders.Checks.line006part054
#print axioms SmallProjectiveOrders.Checks.line006part055
#print axioms SmallProjectiveOrders.Checks.line006part056
#print axioms SmallProjectiveOrders.Checks.line006part057
#print axioms SmallProjectiveOrders.Checks.line006part058
#print axioms SmallProjectiveOrders.Checks.line006part059
#print axioms SmallProjectiveOrders.Checks.line006part060
#print axioms SmallProjectiveOrders.Checks.line006part061
#print axioms SmallProjectiveOrders.Checks.line006part062
#print axioms SmallProjectiveOrders.Checks.line006part063
#print axioms SmallProjectiveOrders.Checks.line006part064
#print axioms SmallProjectiveOrders.Checks.line006part065
#print axioms SmallProjectiveOrders.Checks.line006part066
#print axioms SmallProjectiveOrders.Checks.line006part067
#print axioms SmallProjectiveOrders.Checks.line006part068
#print axioms SmallProjectiveOrders.Checks.line006part069
#print axioms SmallProjectiveOrders.Checks.line006part070
#print axioms SmallProjectiveOrders.Checks.line006part071
#print axioms SmallProjectiveOrders.Checks.line006part072
#print axioms SmallProjectiveOrders.Checks.line006part073
#print axioms SmallProjectiveOrders.Checks.line006part074
#print axioms SmallProjectiveOrders.Checks.line006part075
#print axioms SmallProjectiveOrders.Checks.line006part076
#print axioms SmallProjectiveOrders.Checks.line006part077
#print axioms SmallProjectiveOrders.Checks.line006part078
#print axioms SmallProjectiveOrders.Checks.line006part079
#print axioms SmallProjectiveOrders.Checks.line006part080
#print axioms SmallProjectiveOrders.Checks.line006part081
#print axioms SmallProjectiveOrders.Checks.line006part082
#print axioms SmallProjectiveOrders.Checks.line006part083
#print axioms SmallProjectiveOrders.Checks.line006part084
#print axioms SmallProjectiveOrders.Checks.line006part085
#print axioms SmallProjectiveOrders.Checks.line006part086
#print axioms SmallProjectiveOrders.Checks.line006part087
#print axioms SmallProjectiveOrders.Checks.line006part088
#print axioms SmallProjectiveOrders.Checks.line006part089
#print axioms SmallProjectiveOrders.Checks.line006part090
#print axioms SmallProjectiveOrders.Checks.line006part091
#print axioms SmallProjectiveOrders.Checks.line007part000
#print axioms SmallProjectiveOrders.Checks.line007part003
#print axioms SmallProjectiveOrders.Checks.line007part006
#print axioms SmallProjectiveOrders.Checks.line007part009
#print axioms SmallProjectiveOrders.Checks.line007part012
#print axioms SmallProjectiveOrders.Checks.line007part015
#print axioms SmallProjectiveOrders.Checks.line007part018
#print axioms SmallProjectiveOrders.Checks.line007part021
#print axioms SmallProjectiveOrders.Checks.line007part024
#print axioms SmallProjectiveOrders.Checks.line007part027
#print axioms SmallProjectiveOrders.Checks.line007part030
#print axioms SmallProjectiveOrders.Checks.line007part033
#print axioms SmallProjectiveOrders.Checks.line007part036
#print axioms SmallProjectiveOrders.Checks.line008part000
#print axioms SmallProjectiveOrders.Checks.line008part003
#print axioms SmallProjectiveOrders.Checks.line008part006
#print axioms SmallProjectiveOrders.Checks.line008part009
#print axioms SmallProjectiveOrders.Checks.line008part012
#print axioms SmallProjectiveOrders.Checks.line008part015
#print axioms SmallProjectiveOrders.Checks.line008part018
#print axioms SmallProjectiveOrders.Checks.line008part021
#print axioms SmallProjectiveOrders.Checks.line008part024
#print axioms SmallProjectiveOrders.Checks.line008part027
#print axioms SmallProjectiveOrders.Checks.line008part030
#print axioms SmallProjectiveOrders.Checks.line008part033
#print axioms SmallProjectiveOrders.Checks.line009part000
#print axioms SmallProjectiveOrders.Checks.line009part003
#print axioms SmallProjectiveOrders.Checks.line009part006
#print axioms SmallProjectiveOrders.Checks.line009part009
#print axioms SmallProjectiveOrders.Checks.line009part012
#print axioms SmallProjectiveOrders.Checks.line009part015
#print axioms SmallProjectiveOrders.Checks.line009part018
#print axioms SmallProjectiveOrders.Checks.line009part021
#print axioms SmallProjectiveOrders.Checks.line009part024
#print axioms SmallProjectiveOrders.Checks.line009part027
#print axioms SmallProjectiveOrders.Checks.line010part000
#print axioms SmallProjectiveOrders.Checks.line010part003
#print axioms SmallProjectiveOrders.Checks.line010part006
#print axioms SmallProjectiveOrders.Checks.line010part009
#print axioms SmallProjectiveOrders.Checks.line010part012
#print axioms SmallProjectiveOrders.Checks.line010part015
#print axioms SmallProjectiveOrders.Checks.line010part018
#print axioms SmallProjectiveOrders.Checks.line010part021
#print axioms SmallProjectiveOrders.Checks.line010part024
#print axioms SmallProjectiveOrders.Checks.line010part027
#print axioms SmallProjectiveOrders.Checks.line010part030
#print axioms SmallProjectiveOrders.Checks.line010part033
#print axioms SmallProjectiveOrders.Checks.line010part036
#print axioms SmallProjectiveOrders.Checks.line010part039
#print axioms SmallProjectiveOrders.Checks.line010part042
#print axioms SmallProjectiveOrders.Checks.line010part045
#print axioms SmallProjectiveOrders.Checks.line010part048
#print axioms SmallProjectiveOrders.Checks.line010part051
#print axioms SmallProjectiveOrders.Checks.line011part000
#print axioms SmallProjectiveOrders.Checks.line011part003
#print axioms SmallProjectiveOrders.Checks.line011part006
#print axioms SmallProjectiveOrders.Checks.line011part009
#print axioms SmallProjectiveOrders.Checks.line011part012
#print axioms SmallProjectiveOrders.Checks.line011part015
#print axioms SmallProjectiveOrders.Checks.line011part018
#print axioms SmallProjectiveOrders.Checks.line011part021
#print axioms SmallProjectiveOrders.Checks.line011part024
#print axioms SmallProjectiveOrders.Checks.line012part000
#print axioms SmallProjectiveOrders.Checks.line012part003
#print axioms SmallProjectiveOrders.Checks.line012part006
#print axioms SmallProjectiveOrders.Checks.line012part009
#print axioms SmallProjectiveOrders.Checks.line012part012
#print axioms SmallProjectiveOrders.Checks.line012part015
#print axioms SmallProjectiveOrders.Checks.line012part018
#print axioms SmallProjectiveOrders.Checks.line012part021
#print axioms SmallProjectiveOrders.Checks.line012part024
#print axioms SmallProjectiveOrders.Checks.line012part027
#print axioms SmallProjectiveOrders.Checks.line012part030
#print axioms SmallProjectiveOrders.Checks.line012part033
#print axioms SmallProjectiveOrders.Checks.line012part036
#print axioms SmallProjectiveOrders.Checks.line012part039
#print axioms SmallProjectiveOrders.Checks.line012part042
#print axioms SmallProjectiveOrders.Checks.line013
#print axioms SmallProjectiveOrders.Checks.line014
#print axioms SmallProjectiveOrders.Checks.line015
#print axioms SmallProjectiveOrders.Checks.line016
#print axioms SmallProjectiveOrders.Checks.line017
#print axioms SmallProjectiveOrders.Checks.line018
#print axioms SmallProjectiveOrders.Checks.line019
#print axioms SmallProjectiveOrders.Checks.line020
#print axioms SmallProjectiveOrders.Checks.line021
#print axioms SmallProjectiveOrders.Checks.line022
#print axioms SmallProjectiveOrders.Checks.line023
#print axioms SmallProjectiveOrders.Checks.line024
#print axioms SmallProjectiveOrders.Checks.line025
#print axioms SmallProjectiveOrders.Checks.line026
#print axioms SmallProjectiveOrders.Checks.line027
#print axioms SmallProjectiveOrders.Checks.line028
#print axioms SmallProjectiveOrders.Checks.line029
#print axioms SmallProjectiveOrders.Checks.line030
#print axioms SmallProjectiveOrders.Checks.line031
#print axioms SmallProjectiveOrders.Checks.line032
#print axioms SmallProjectiveOrders.Checks.line033
#print axioms SmallProjectiveOrders.Checks.line034
#print axioms SmallProjectiveOrders.Checks.line035
#print axioms SmallProjectiveOrders.Checks.line036
#print axioms SmallProjectiveOrders.Checks.line037
#print axioms SmallProjectiveOrders.Checks.line038
#print axioms SmallProjectiveOrders.Checks.line039
#print axioms SmallProjectiveOrders.Checks.line040
#print axioms SmallProjectiveOrders.Checks.line041
#print axioms SmallProjectiveOrders.Checks.line042
#print axioms SmallProjectiveOrders.Checks.line043
#print axioms SmallProjectiveOrders.Checks.line044
#print axioms SmallProjectiveOrders.Checks.line045
#print axioms SmallProjectiveOrders.Checks.line046
#print axioms SmallProjectiveOrders.Checks.line047
#print axioms SmallProjectiveOrders.Checks.line048
#print axioms SmallProjectiveOrders.Checks.line049
#print axioms SmallProjectiveOrders.Checks.line050
#print axioms SmallProjectiveOrders.Checks.line051
#print axioms SmallProjectiveOrders.Checks.line052
#print axioms SmallProjectiveOrders.Checks.line053
#print axioms SmallProjectiveOrders.Checks.line054
#print axioms SmallProjectiveOrders.Checks.line055
#print axioms SmallProjectiveOrders.Checks.line056
#print axioms SmallProjectiveOrders.Checks.line057
#print axioms SmallProjectiveOrders.Checks.line058
#print axioms SmallProjectiveOrders.Checks.line059
#print axioms SmallProjectiveOrders.Checks.line060
#print axioms SmallProjectiveOrders.Checks.line061
#print axioms SmallProjectiveOrders.Checks.line062
#print axioms SmallProjectiveOrders.Checks.line063
#print axioms SmallProjectiveOrders.Checks.line064
#print axioms SmallProjectiveOrders.Checks.line065
#print axioms SmallProjectiveOrders.Checks.line066
#print axioms SmallProjectiveOrders.Checks.line067
#print axioms SmallProjectiveOrders.Checks.line068
#print axioms SmallProjectiveOrders.Checks.line069
#print axioms SmallProjectiveOrders.Checks.line070
#print axioms SmallProjectiveOrders.Checks.line071
#print axioms SmallProjectiveOrders.Checks.line072
#print axioms SmallProjectiveOrders.Checks.line073
#print axioms SmallProjectiveOrders.Checks.line074
#print axioms SmallProjectiveOrders.Checks.line075
#print axioms SmallProjectiveOrders.Checks.line076
#print axioms SmallProjectiveOrders.Checks.line077
#print axioms SmallProjectiveOrders.Checks.line078
#print axioms SmallProjectiveOrders.Checks.line079
#print axioms SmallProjectiveOrders.Checks.line080
#print axioms SmallProjectiveOrders.Checks.line081
#print axioms SmallProjectiveOrders.Checks.line082
#print axioms SmallProjectiveOrders.Checks.line083
#print axioms SmallProjectiveOrders.Checks.line084
#print axioms SmallProjectiveOrders.Checks.line085
#print axioms SmallProjectiveOrders.Checks.line086
#print axioms SmallProjectiveOrders.Checks.line087
#print axioms SmallProjectiveOrders.Checks.line088
#print axioms SmallProjectiveOrders.Checks.line089
#print axioms SmallProjectiveOrders.Checks.line090
#print axioms SmallProjectiveOrders.Checks.line091
#print axioms SmallProjectiveOrders.Checks.line092
#print axioms SmallProjectiveOrders.Checks.line093
#print axioms SmallProjectiveOrders.Checks.line094
#print axioms SmallProjectiveOrders.Checks.line095
#print axioms SmallProjectiveOrders.Checks.line096
#print axioms SmallProjectiveOrders.Checks.line097
#print axioms SmallProjectiveOrders.Checks.line098
#print axioms SmallProjectiveOrders.Checks.line099
#print axioms SmallProjectiveOrders.Checks.line100
#print axioms SmallProjectiveOrders.Checks.line101
#print axioms SmallProjectiveOrders.Checks.line102
#print axioms SmallProjectiveOrders.Checks.line103
#print axioms SmallProjectiveOrders.Checks.line104
#print axioms SmallProjectiveOrders.Checks.line105
#print axioms SmallProjectiveOrders.Checks.line106
#print axioms SmallProjectiveOrders.Checks.line107
#print axioms SmallProjectiveOrders.Checks.line108
#print axioms SmallProjectiveOrders.Checks.line109
#print axioms SmallProjectiveOrders.Checks.line110
#print axioms SmallProjectiveOrders.Checks.line111
#print axioms SmallProjectiveOrders.Checks.line112
#print axioms SmallProjectiveOrders.Checks.line113
#print axioms SmallProjectiveOrders.Checks.line114
#print axioms SmallProjectiveOrders.Checks.line115
#print axioms SmallProjectiveOrders.Checks.line116
#print axioms SmallProjectiveOrders.Checks.line117
#print axioms SmallProjectiveOrders.Checks.line118
#print axioms SmallProjectiveOrders.Checks.line119
#print axioms SmallProjectiveOrders.Checks.line120
#print axioms SmallProjectiveOrders.Checks.line121
#print axioms SmallProjectiveOrders.Checks.line122
#print axioms SmallProjectiveOrders.Checks.line123
#print axioms SmallProjectiveOrders.Checks.line124
#print axioms SmallProjectiveOrders.Checks.line125
#print axioms SmallProjectiveOrders.Checks.line126
#print axioms SmallProjectiveOrders.Checks.line127
#print axioms SmallProjectiveOrders.Checks.line128
#print axioms SmallProjectiveOrders.Checks.line129
#print axioms SmallProjectiveOrders.Checks.line130
#print axioms SmallProjectiveOrders.Checks.line131
#print axioms SmallProjectiveOrders.Checks.line132
#print axioms SmallProjectiveOrders.Checks.line133
#print axioms SmallProjectiveOrders.Checks.line134
#print axioms SmallProjectiveOrders.Checks.line135
#print axioms SmallProjectiveOrders.Checks.line136
#print axioms SmallProjectiveOrders.Checks.line137
#print axioms SmallProjectiveOrders.Checks.line138
#print axioms SmallProjectiveOrders.Checks.line139
#print axioms SmallProjectiveOrders.Checks.line140
#print axioms SmallProjectiveOrders.Checks.line141
#print axioms SmallProjectiveOrders.Checks.line142
#print axioms SmallProjectiveOrders.Checks.line143
#print axioms SmallProjectiveOrders.Checks.line144
