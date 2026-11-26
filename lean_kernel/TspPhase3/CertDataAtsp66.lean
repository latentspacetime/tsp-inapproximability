import TspPhase3.RatKernel

namespace TspPhase3

structure IvCert66 where
  xLo : Q
  xHi : Q
  e : Q
  c : Q
  u : Q
  v : Q × Q × Q × Q

def intervals66 : List IvCert66 := [
  { xLo := Q.pos (1) (127), xHi := Q.pos (1) (63), e := Q.pos (409) (130815), c := Q.pos (130816) (408), u := Q.pos (517) (1961), v := (Q.pos (1) (0), Q.pos (409) (57471), Q.pos (381) (95487), Q.pos (1) (0)) },
  { xLo := Q.pos (1) (63), xHi := Q.pos (1) (31), e := Q.pos (595) (111743), c := Q.pos (111744) (594), u := Q.pos (379) (1283), v := (Q.pos (1) (0), Q.pos (47) (3639), Q.pos (911) (120063), Q.pos (1) (0)) },
  { xLo := Q.pos (1) (31), xHi := Q.pos (1) (15), e := Q.pos (423) (46911), c := Q.pos (46912) (422), u := Q.pos (931) (2815), v := (Q.pos (1) (0), Q.pos (449) (19135), Q.pos (227) (15711), Q.pos (1) (0)) },
  { xLo := Q.pos (1) (15), xHi := Q.pos (1) (7), e := Q.pos (1049) (68607), c := Q.pos (53696) (820), u := Q.pos (296) (796), v := (Q.pos (1) (0), Q.pos (339) (7855), Q.pos (239) (8575), Q.pos (1) (0)) },
  { xLo := Q.pos (1) (7), xHi := Q.pos (1) (3), e := Q.pos (471) (11055), c := Q.pos (11056) (470), u := Q.pos (1331) (2795), v := (Q.pos (1) (0), Q.pos (181) (1227), Q.pos (717) (6831), Q.pos (827) (829)) },
  { xLo := Q.pos (1) (3), xHi := Q.pos (3) (7), e := Q.pos (605) (8127), c := Q.pos (8152) (764), u := Q.pos (101) (171), v := (Q.pos (1) (0), Q.pos (611) (1939), Q.pos (663) (2743), Q.pos (199) (201)) },
  { xLo := Q.pos (3) (7), xHi := Q.pos (1) (1), e := Q.pos (287) (2879), c := Q.pos (1563) (934), u := Q.pos (401) (454), v := (Q.pos (1) (0), Q.pos (731) (939), Q.pos (617) (901), Q.pos (233) (247)) },
  { xLo := Q.pos (1) (1), xHi := Q.pos (5) (7), e := Q.pos (1517) (15215), c := Q.pos (863) (1573), u := Q.pos (455) (400), v := (Q.pos (555) (745), Q.pos (1) (0), Q.pos (499) (533), Q.pos (593) (901)) },
  { xLo := Q.pos (5) (7), xHi := Q.pos (3) (3), e := Q.pos (465) (6207), c := Q.pos (163) (1833), u := Q.pos (1049) (614), v := (Q.pos (107) (348), Q.pos (1) (0), Q.pos (335) (340), Q.pos (419) (1783)) },
  { xLo := Q.pos (3) (3), xHi := Q.pos (1) (0), e := Q.pos (589) (73855), c := Q.pos (1669) (16007167), u := Q.pos (3752) (498), v := (Q.pos (677) (54015), Q.pos (1) (0), Q.pos (1) (0), Q.pos (251) (55039)) }
]

end TspPhase3
