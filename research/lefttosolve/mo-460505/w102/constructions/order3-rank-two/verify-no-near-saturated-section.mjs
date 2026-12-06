// Exact 17-label section extension obstruction. Two exhaustive traversals; no numerical solver or cutoffs.
// Pinned inputs: 19920ff52def5c02e2a43bc3ea62575198038b71, verify-near-saturated-sections.mjs and verify-no-saturated-section.mjs.
// All nine sections obey the established at-most-17 bound.

// All 30 direct deletion representatives, from the pinned near-saturated catalogue.
const reps=[
  [
    [
      1,
      3,
      9,
      13
    ],
    [
      3154449,
      2753569,
      67117312,
      16781312
    ],
    0,
    [
      3,
      7
    ]
  ],
  [
    [
      1,
      3,
      9,
      13
    ],
    [
      3154449,
      2753569,
      67117056,
      16781440
    ],
    0,
    [
      2,
      8
    ]
  ],
  [
    [
      1,
      3,
      9,
      13
    ],
    [
      3154449,
      2753568,
      67117312,
      16781440
    ],
    0,
    [
      1,
      0
    ]
  ],
  [
    [
      1,
      3,
      9,
      13
    ],
    [
      3154449,
      2753537,
      67117312,
      16781440
    ],
    0,
    [
      1,
      5
    ]
  ],
  [
    [
      1,
      3,
      9,
      13
    ],
    [
      3154433,
      2753569,
      67117312,
      16781440
    ],
    0,
    [
      0,
      4
    ]
  ],
  [
    [
      1,
      3,
      9,
      13
    ],
    [
      3154448,
      2753569,
      67117312,
      16781440
    ],
    0,
    [
      0,
      0
    ]
  ],
  [
    [
      1,
      3,
      10,
      14
    ],
    [
      3154449,
      2753569,
      67117312,
      16781312
    ],
    1,
    [
      3,
      7
    ]
  ],
  [
    [
      1,
      3,
      10,
      14
    ],
    [
      3154449,
      2753569,
      67117056,
      16781440
    ],
    1,
    [
      2,
      8
    ]
  ],
  [
    [
      1,
      3,
      10,
      14
    ],
    [
      3154449,
      2753568,
      67117312,
      16781440
    ],
    1,
    [
      1,
      0
    ]
  ],
  [
    [
      1,
      3,
      10,
      14
    ],
    [
      3154449,
      2753537,
      67117312,
      16781440
    ],
    1,
    [
      1,
      5
    ]
  ],
  [
    [
      1,
      3,
      10,
      14
    ],
    [
      3154448,
      2753569,
      67117312,
      16781440
    ],
    1,
    [
      0,
      0
    ]
  ],
  [
    [
      1,
      3,
      10,
      14
    ],
    [
      3154433,
      2753569,
      67117312,
      16781440
    ],
    1,
    [
      0,
      4
    ]
  ],
  [
    [
      1,
      4,
      10,
      13
    ],
    [
      3154449,
      2753569,
      67117056,
      16781440
    ],
    2,
    [
      2,
      8
    ]
  ],
  [
    [
      1,
      4,
      10,
      13
    ],
    [
      2433033,
      16778368,
      2687752,
      67109888
    ],
    3,
    [
      3,
      0
    ]
  ],
  [
    [
      1,
      4,
      10,
      13
    ],
    [
      2756641,
      33562632,
      2368530,
      264192
    ],
    4,
    [
      3,
      7
    ]
  ],
  [
    [
      1,
      4,
      10,
      13
    ],
    [
      2433033,
      16778240,
      2687752,
      67109889
    ],
    3,
    [
      1,
      7
    ]
  ],
  [
    [
      1,
      4,
      10,
      13
    ],
    [
      2756641,
      33562624,
      2368530,
      264320
    ],
    4,
    [
      1,
      3
    ]
  ],
  [
    [
      1,
      4,
      10,
      13
    ],
    [
      4210688,
      8389136,
      950275,
      2392594
    ],
    5,
    [
      0,
      5
    ]
  ],
  [
    [
      1,
      4,
      10,
      13
    ],
    [
      3154448,
      2753569,
      67117312,
      16781440
    ],
    2,
    [
      0,
      0
    ]
  ],
  [
    [
      1,
      4,
      10,
      13
    ],
    [
      3154433,
      2753569,
      67117312,
      16781440
    ],
    2,
    [
      0,
      4
    ]
  ],
  [
    [
      1,
      4,
      10,
      13
    ],
    [
      2433033,
      16778368,
      2687744,
      67109889
    ],
    3,
    [
      2,
      3
    ]
  ],
  [
    [
      1,
      4,
      10,
      13
    ],
    [
      2433033,
      16778368,
      2687496,
      67109889
    ],
    3,
    [
      2,
      8
    ]
  ],
  [
    [
      1,
      4,
      10,
      13
    ],
    [
      2756641,
      33562632,
      2368514,
      264320
    ],
    4,
    [
      2,
      4
    ]
  ],
  [
    [
      1,
      4,
      10,
      13
    ],
    [
      2756641,
      33562632,
      2368528,
      264320
    ],
    4,
    [
      2,
      1
    ]
  ],
  [
    [
      1,
      4,
      10,
      13
    ],
    [
      2756640,
      33562632,
      2368530,
      264320
    ],
    4,
    [
      0,
      0
    ]
  ],
  [
    [
      1,
      4,
      10,
      13
    ],
    [
      2756609,
      33562632,
      2368530,
      264320
    ],
    4,
    [
      0,
      5
    ]
  ],
  [
    [
      1,
      4,
      10,
      13
    ],
    [
      2433025,
      16778368,
      2687752,
      67109889
    ],
    3,
    [
      0,
      3
    ]
  ],
  [
    [
      1,
      4,
      10,
      13
    ],
    [
      2433032,
      16778368,
      2687752,
      67109889
    ],
    3,
    [
      0,
      0
    ]
  ],
  [
    [
      1,
      4,
      10,
      13
    ],
    [
      4210720,
      8389136,
      950273,
      2392594
    ],
    5,
    [
      2,
      1
    ]
  ],
  [
    [
      1,
      4,
      10,
      13
    ],
    [
      4210720,
      8389136,
      950274,
      2392594
    ],
    5,
    [
      2,
      0
    ]
  ]
];
const certs={
 0:[[4,5,250,274,297,895,904,910,1137,1139,1150,1151,1155,1157,1379,1385,1390,1393,1399,1402]],
 1:[[4,5,250,274,297,814,823,829,1056,1058,1069,1070,1074,1076,1298,1304,1309,1312,1318,1321]],
 5:[[1,3,326,327,351,359,382,386,811,813,820,822,828,835,1142,1144,1160,1221,1229,1238]]
};
const N=2187,V=Array.from({length:N},(_,x)=>Array.from({length:7},(_,i)=>Math.floor(x/3**(6-i))%3));
const enc=v=>v.reduce((n,x)=>3*n+(x%3+3)%3,0);
const canonical=x=>Math.min(x,enc(V[x].map(a=>-a)));
const ix=V.map((_,x)=>canonical(x));
const projective=V.map((_,x)=>x).filter(x=>x&&ix[x]===x);
const dot=(a,b)=>V[a].reduce((s,x,i)=>s+x*V[b][i],0)%3;
const g=x=>{const [a,b,z,d,e,f,h]=V[x];return ix[enc([a+d,b+e,z,d+f,e+h,f,h])];};
const F=x=>{const [a,b,z,d,e,f,h]=V[x];return ix[enc([a+2*z,b+2*z,2*z,d,e,f,h])];};
const ts=[[0,1],[1,0],[1,1],[1,2]];
const plus=new Uint16Array(N*N),minus=new Uint16Array(N*N);
for(const x of projective)for(const y of projective)if(y<x){
 plus[x*N+y]=plus[y*N+x]=ix[enc(V[x].map((a,k)=>a+V[y][k]))];
 minus[x*N+y]=minus[y*N+x]=ix[enc(V[x].map((a,k)=>a-V[y][k]))];
}
const pair=(x,y)=>[plus[x*N+y],minus[x*N+y]];
function assert(v,msg){if(!v)throw Error(msg);}
function orbit(i,z,k){
 const [t,s]=ts[i],v=Math.floor(k/9),c=k%9;
 const x=ix[enc([Math.floor(c/3),c%3,z,-v*s,v*t,t,s])];
 const p=[x,g(x),g(g(x))];assert(new Set(p).size===3&&g(p[2])===x,'orbit');
 return p;
}
function count(m){let n=0;while(m){m&=m-1;n++;}return n;}
function search(id){
 const [Q,M,parent,removed]=reps[id],base=Q.map(q=>81*q),C=[];
 for(let i=0;i<4;i++)for(let k=0;k<27;k++)if(M[i]&(1<<k))base.push(...orbit(i,0,k));
 const S=new Uint8Array(N);
 for(const x of base){assert(!S[x],'duplicate base');S[x]=1;}
 assert(base.length===55,'base size');
 for(let i=0;i<base.length;i++)for(let j=0;j<i;j++)for(let x of pair(base[i],base[j]))assert(x&&!S[x],'base cap');
 function capExtra(p){
  const s=new Uint8Array(S);for(const x of p){if(s[x])return false;s[x]=1;}
  for(let i=0;i<p.length;i++){for(const y of base)if(pair(p[i],y).some(x=>s[x]))return false;
   for(let j=0;j<i;j++)if(pair(p[i],p[j]).some(x=>s[x]))return false;
  }return true;
 }
 for(let i=0;i<4;i++)for(let h=1;h<3;h++)for(let k=0;k<27;k++){
  const p=orbit(i,h,k);if(capExtra(p))C.push({i,h,k,p});
 }
 const B=C.map((_,i)=>1n<<BigInt(i)),index=new Map(B.map((b,i)=>[b,i])),full=B.reduce((a,b)=>a|b,0n);
 const owner=new Int16Array(N).fill(-1),adj=C.map(()=>0n),forb=C.map(()=>C.map(()=>0n));
 for(let i=0;i<C.length;i++)for(let x of C[i].p){assert(owner[x]===-1,'orbit partition');owner[x]=i;}
 for(let i=0;i<C.length;i++)for(let j=0;j<i;j++)if(capExtra([...C[i].p,...C[j].p])){
  adj[i]|=B[j];adj[j]|=B[i];let f=0n;
  for(let x of C[i].p)for(let y of C[j].p)for(let z of pair(x,y))if(owner[z]>=0)f|=B[owner[z]];
  forb[i][j]=forb[j][i]=f;
 }
 const bad=[];
 for(const normals of certs[parent]??[]){
  const coef=new Int16Array(N);
  for(const x of projective){for(const y of [x,g(x),g(g(x))])for(let j=0;j<normals.length;j++)if(dot(normals[j],y)===0)coef[x]+=j<2?1:3;}
  assert(normals.length===20&&24*168>108*33,'certificate constants');
  for(const f of parent===0?[x=>x,F]:[x=>x]){
   assert(base.every(x=>coef[f(x)]<=33),'base certificate');
   let mask=0n;for(let i=0;i<C.length;i++)if(C[i].p.some(x=>coef[f(x)]>33))mask|=B[i];
   
   bad.push(mask);
  }
 }
 const groups=[],caps=[],member=C.map(()=>[]);
 function group(cap,pred){const k=groups.length;let m=0n;for(let i=0;i<C.length;i++)if(pred(C[i])){m|=B[i];member[i].push(k);}groups.push(m);caps.push(cap);}
 for(let i=0;i<4;i++)group(12-count(M[i]),c=>c.i===i);
 for(let i=0;i<4;i++)for(let h=1;h<3;h++)group(6,c=>c.i===i&&c.h===h);
 // All nine sections have at most 17 labels by NO-SATURATED-SECTION.md.
 for(let x=0;x<3;x++)for(let y=0;y<3;y++){
 const z=[y,x,(x+y)%3,(x+2*y)%3];
 group(17-z.reduce((n,h,i)=>n+(h===0?count(M[i]):0),0),c=>c.h===z[c.i]);}
 // Near-saturated zero section has no additional labels.
 const chosen=[];let nodes=0,witnessNodes=0,leaves=0;
 function descend(P,v,continuation){
  let q=P&adj[v];for(const u of chosen)q&=~forb[v][u];
  for(const k of member[v])if(--caps[k]===0)q&=~groups[k];
  chosen.push(v);continuation(q);chosen.pop();
  for(const k of member[v])caps[k]++;
 }
 // The first implementation used globally ordered greedy-color DFS.
 // Here enumerate a mandatory witness for every hyperplane certificate
 // before searching the remainder. This is a different partition.
 function mandatory(P){
  witnessNodes++;
  const b=bad.find(m=>!chosen.some(v=>m&B[v]));
  if(b!==undefined){
   let q=P&b;
   while(q){let bit=q&-q,v=index.get(bit);q^=bit;descend(P,v,mandatory);P^=bit;}
   return;
  }
  clique(P);
 }
 function clique(P){
  nodes++;
  if(chosen.length===19){leaves++;return;}
  let r=P,order=[],color=[],n=0;
  while(r){n++;let q=r;while(q){let bit=q&-q,v=index.get(bit);order.push(v);color.push(n);r^=bit;q&=~(bit|adj[v]);}}
  for(let k=order.length-1;k>=0;k--){if(chosen.length+color[k]<19)return;let v=order[k];descend(P,v,clique);P^=B[v];}
 }
 mandatory(full);
 const primary={witnessNodes,nodes,leaves};
 // Second search: no witness partition. Check whether each unsatisfied cut
 // retains a candidate. Reverse greedy-color vertex order.
 let nodes2=0,leaves2=0,cutPrunes=0;
 function other(P){
  nodes2++;
  for(const b of bad)if(!chosen.some(v=>b&B[v])&&!(P&b)){cutPrunes++;return;}
  if(chosen.length===19){leaves2++;return;}
  let r=P,order=[],color=[],n=0;
  while(r){n++;let q=r;while(q){let v=q.toString(2).length-1,bit=B[v];order.push(v);color.push(n);r^=bit;q&=~(bit|adj[v]);}}
  for(let k=order.length-1;k>=0;k--){if(chosen.length+color[k]<19)return;let v=order[k];descend(P,v,other);P^=B[v];}
 }
 other(full);
 assert(primary.leaves===leaves2,'independent traversal disagreement');
 return {id,parent,removed,candidates:C.length,cuts:bad.length,primary,secondary:{nodes:nodes2,leaves:leaves2,cutPrunes}};
}
function run(){
 const out=reps.map((_,i)=>search(i));
 assert(out.every(r=>r.primary.leaves===0&&r.secondary.leaves===0),'unexpected surviving 112-cap with necessary weights');
 return out;
}
console.log(JSON.stringify(run()));
