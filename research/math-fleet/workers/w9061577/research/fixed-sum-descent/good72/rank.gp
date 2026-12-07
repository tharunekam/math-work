\\ The only descent input in the proof is the PARI rank upper bound.
\\ Run: gp -fq rank.gp
{
  my(E=ellinit([-9,-14460768]), P=[2242389,3357889740], r);
  if (!ellisoncurve(E,P), error("P is off E"));
  r=ellrank(E,0,[P]);
  if (r[1]!=1 || r[2]!=1, error("unexpected rank interval: ",r));
  print(["j72",E.a4,E.a6,P,"rank interval",[r[1],r[2]]]);
}
