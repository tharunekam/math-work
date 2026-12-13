function main(){
 const add=(a,b)=>[a[0]+b[0],a[1]+b[1]], sub=(a,b)=>[a[0]-b[0],a[1]-b[1]], mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]], norm=a=>a[0]*a[0]+a[1]*a[1], key=a=>a.join(","), gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a}, mod=(x,p)=>(x%p+p)%p;
 const D={triangle:[[0,0],[1,0],[0,1]],line:[[0,0],[1,0],[2,0]],sidon:[[0,0],[1,0],[0,1],[2,2]],square:[[0,0],[1,0],[0,1],[1,1]]};
 function recurrence(q,k){let states=new Map([[(1<<q)-1,1n]]),o=0n; // independent subset automaton: state is mask of diagonal labels, negative codes encode a single offdiagonal pair
  for(let j=0;j<k;j++){const next=new Map(),inc=(s,v)=>next.set(s,(next.get(s)||0n)+v);
   for(const [s,v] of states){const prev=[];if(s<0){const t=-s-1;prev.push([Math.floor(t/q),t%q]);}else for(let a=0;a<q;a++)if(s&(1<<a))prev.push([a,a]);
    let diag=0;for(let a=0;a<q;a++)for(let b=0;b<q;b++)if(prev.some(([x,y])=>x!==a&&y!==b)){if(a===b)diag|=1<<a;else inc(-1-a*q-b,v);}if(diag)inc(diag,v);
   }states=next;
  }return [...states.values()].reduce((a,b)=>a+b,0n);
 }
 function case_(as,name,proper){
  const k=as.length,g=as.map(a=>[BigInt(a),1n]),p=g.map(norm),P=p.reduce((a,b)=>a*b,1n);
  const W=Array.from({length:k+1},(_,j)=>g.reduce((w,t,l)=>mul(w,l<j?t:[t[0],-t[1]]),[1n,0n]));
  const C=D[name].map(c=>c.map(BigInt)),q=C.length;
  let words=[{z:[0n,0n],last:-1}];
  for(let j=0;j<k;j++){const newWords=[];for(const w of words)for(let t=0;t<q;t++)if(!proper||t!==w.last)newWords.push({z:add(w.z,mul(C[t],W[j])),last:t});words=newWords;}
  const A=words.map(w=>w.z),B=A.map(z=>add(z,W[k])),n=A.length;
  if(new Set(A.map(key)).size!==n||new Set([...A,...B].map(key)).size!==2*n)throw Error("noninjective");
  const H=new Map(),V=new Set(),pinsB=Array.from({length:n},()=>new Map());let maxA=0,minA=n;
  for(const a of A){const h=new Map();for(let j=0;j<n;j++){const v=sub(a,B[j]),l=norm(v);V.add(key(v));H.set(l,(H.get(l)||0)+1);h.set(l,(h.get(l)||0)+1);pinsB[j].set(l,(pinsB[j].get(l)||0)+1);}maxA=Math.max(maxA,...h.values());minA=Math.min(minA,h.size);}
  let G=0n,hash=0n;const M=2305843009213693951n;
  for(const l of [...H.keys()].sort((a,b)=>a<b?-1:a>b?1:0)){G=gcd(G,l);hash=(hash*1000003n+l+BigInt(H.get(l)))%M;}
  const R2=[...A,...B].reduce((r,a)=>norm(a)>r?norm(a):r,0n);
  const separated=p.every((m,j)=>{const residues=new Set();for(let a=0;a<q;a++)for(let b=0;b<q;b++)if(a!==b){const v=sub(C[a],C[b]);residues.add(mod(v[0]+BigInt(as[j])*v[1],m).toString());}return residues.size===q*(q-1)&&!residues.has("0");});
  const predicted=proper?recurrence(q,k):BigInt(q*(q-1)+1)**BigInt(k);
  if(separated&&BigInt(V.size)!==predicted)throw Error("automaton mismatch");
  const gridA=[],gridB=[],side=Math.ceil(Math.sqrt(2*n))+2;
  const pts=[];for(let x=-side;x<=side;x++)for(let y=-side;y<=side;y++)pts.push([x,y]);pts.sort((a,b)=>(a[0]**2+a[1]**2-b[0]**2-b[1]**2)||a[0]-b[0]||a[1]-b[1]);
  for(const t of pts){const list=((t[0]+t[1])%2===0)?gridA:gridB;if(list.length<n)list.push(t);}
  const grid=new Set();for(const a of gridA)for(const b of gridB)grid.add((a[0]-b[0])**2+(a[1]-b[1])**2);
  return {as,name,proper,n,edges:n*n,K:H.size,V:V.size,predictedV:separated?predicted.toString():null,primitive:G===1n,gcd:G.toString(),P:P.toString(),R2:R2.toString(),subperiod:R2<P*P,maxA,minA,maxB:Math.max(...pinsB.map(h=>Math.max(...h.values()))),minB:Math.min(...pinsB.map(h=>h.size)),gridK:grid.size,hash:hash.toString()};
 }
 const cases=[];
 for(const as of [[6,6,6],[6,6,6,6],[6,6,6,6,6],[6,10,54,1004],[6,10,54,1004,10006]])for(const name of ["sidon","square","triangle","line"])cases.push(case_(as,name,true));
 for(const as of [[6,6,6,6],[6,10,54,1004]])for(const name of ["sidon","square","triangle","line"])cases.push(case_(as,name,false));
 for(const as of [[6,6,6,6,6,6],[6,10,54,1004,10006,6]])for(const name of ["sidon","triangle"])cases.push(case_(as,name,true));
 return {cases,automata:[3,4].map(q=>({q,counts:Array.from({length:15},(_,j)=>recurrence(q,j).toString())}))};
}
console.log(JSON.stringify(main()));
