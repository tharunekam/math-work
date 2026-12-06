// Node.js, no external dependencies. All computations below are exact integers.
function adjacent(i,j) {
  if (i>j) return adjacent(j,i);
  if (j<8) return 3<=j-i && j-i<=5;
  if (i<8) return [[8,11],[9,12],[10,13]][i<3?0:i<6?1:2].includes(j);
  const a=i-8,b=j-8;
  if (b<6) return b===a+1 || b-a===5;
  if (b===6) return [0,2,4].includes(a);
  return [1,3,5,6].includes(a);
}

function verifyEight() {
  const u=[2,3,2,2,3,2,3,3,0,0,1,0,0,1,4,4];
  const V=u.map((_,i)=>i), A=V.map(i=>V.map(j=>Number(adjacent(i,j))));
  const sum=v=>v.reduce((s,a)=>s+a,0);
  const energy=v=>sum(V.map(i=>sum(V.map(j=>v[i]*v[j]*A[i][j]))));
  if(sum(A.flat())!==82) throw Error("original edge count");
  const cuts=[];
  for(const L of [[0,1],[4,5]]) for(const B of [[6,7],[2,3,10,13]]) for(const C of [14,15]){
    const S=new Set([...L,...B,C]), x=V.map(i=>S.has(i)?u[i]:0), y=V.map(i=>u[i]-x[i]);
    if(sum(x)!==15 || sum(y)!==15 || energy(x)+energy(y)!==34) throw Error("source cut");
    cuts.push(S);
  }
  const same=V.map(i=>V.map(j=>cuts.filter(S=>S.has(i)===S.has(j)).length));
  const arcs=[];
  for(const i of V) if(u[i]>0) for(const j of V) if(i!==j){
    const L=2*sum(V.map(k=>u[k]*same[i][k]*(A[j][k]-A[i][k])));
    arcs.push({i,j,L});
  }
  const n=arcs.length, forbidden=32767, M=Array.from({length:n},()=>new Int16Array(n));
  const buckets=new Map();
  let compatibleOrdered=0;
  for(let a=0;a<n;a++) for(let b=0;b<n;b++){
    const {i,j,L}=arcs[a], {i:k,j:h,L:K}=arcs[b];
    if(i===h||j===k){M[a][b]=forbidden; continue;}
    const H=same[i][k]*(A[j][h]-A[j][k]-A[i][h]+A[i][k]);
    const row=buckets.get(H)??{count:0,maxL:-Infinity};
    row.count++; row.maxL=Math.max(row.maxL,L+K); buckets.set(H,row);
    M[a][b]=1216-5*(L+K)-25*H;
    compatibleOrdered++;
  }
  const bestForH=new Map();
  let compatibleFour=0, minimum=Infinity, minimizers=0, witness=[];
  for(let a=0;a<n;a++) for(let b=0;b<=a;b++){
    if(M[a][b]===forbidden) continue;
    for(let c=0;c<=b;c++){
      if(M[a][c]===forbidden || M[b][c]===forbidden) continue;
      const partial=M[a][b]+M[a][c]+M[b][c];
      for(let d=0;d<=c;d++){
        if(M[a][d]===forbidden||M[b][d]===forbidden||M[c][d]===forbidden) continue;
        const score=partial+M[a][d]+M[b][d]+M[c][d];
        compatibleFour++;
        const L=arcs[a].L+arcs[b].L+arcs[c].L+arcs[d].L;
        const H=(6*1216-15*L-score)/25;
        if(!Number.isInteger(H))throw Error("exact four-profile");
        if(L>(bestForH.get(H)??-Infinity))bestForH.set(H,L);
        if(score===minimum)minimizers++;
        if(score<minimum){ minimum=score; minimizers=1; witness=[a,b,c,d].map(s=>[arcs[s].i,arcs[s].j]); }
      }
    }
  }
  if(compatibleOrdered!==28572 || minimum!==236 || Math.max(...arcs.map(a=>a.L))!==120)throw Error("four-arc bounds");
  const frontier=[];
  for(const [H,L] of [...bestForH].sort((a,b)=>b[0]-a[0]))
    if(!frontier.length || L>frontier.at(-1)[1])frontier.push([H,L]);
  // At radius 3/35 the increase is 3L/(35*960)+9H/(35*35*48).
  // The common denominator 3528000 yields scores 315L+540H.
  const cap=Math.max(...frontier.map(([H,L])=>315*L+540*H));
  if(cap!==148320 || minimizers!==32 || (3528000*19/450-cap)!==640)throw Error("exact envelope");
  return {source_cuts:cuts.length,source_ordered_pair_ticks:34,normalizing_ticks:30,arcs:n,
    compatible_ordered_pairs:compatibleOrdered,pair_table:[...buckets].sort((a,b)=>a[0]-b[0]),
    compatible_four_multisets:compatibleFour,minimum_four_score:minimum,minimizing_arcs:witness,
    number_of_minimizers:minimizers,pareto_H_L:frontier,transport_radius:"3/35",registered_density_gap:"1/14700"};
}
console.log(JSON.stringify(verifyEight(),null,2));
