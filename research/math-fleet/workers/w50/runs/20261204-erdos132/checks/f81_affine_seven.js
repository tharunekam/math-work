function census(replay=false){
 const q=81, range=n=>Array.from({length:n},(_,i)=>i), digits=a=>range(4).map(i=>Math.floor(a/3**i)%3), enc=v=>v.reduce((s,x,i)=>s+((x%3+3)%3)*3**i,0);
 const D=range(q).map(digits), add=(a,b)=>enc(D[a].map((x,i)=>x+D[b][i])), neg=a=>enc(D[a].map(x=>-x));
 function prod(a,b){
   if(replay){let z=a,r=0;for(const x of D[b]){for(let j=0;j<x;j++)r=add(r,z);const [u,v,w,t]=D[z];z=enc([t,u-t,v,w]);}return r;}
   let w=Array(7).fill(0);for(let i=0;i<4;i++)for(let j=0;j<4;j++)w[i+j]+=D[a][i]*D[b][j];for(let i=6;i>=4;i--){w[i-4]+=w[i];w[i-3]-=w[i];}return enc(w.slice(0,4));
 }
 const M=range(q).map(a=>range(q).map(b=>prod(a,b))), A=range(q).map(a=>range(q).map(b=>add(a,b))), S=range(q).map(a=>range(q).map(b=>add(a,neg(b))));
 const inv=range(q).map(a=>M[a].indexOf(1));if(inv.slice(1).some(x=>x<0))throw Error("not a field");
 const nonsquare=range(q).slice(1).find(a=>!range(q).some(x=>M[x][x]===a));
 const F=[range(q)];for(let i=0;i<3;i++)F.push(F[i].map(x=>M[M[x][x]][x]));
 const key=a=>a.slice().sort((x,y)=>x-y).join(","), parse=s=>s.split(",").map(Number);
 const planes=new Set();
 if(replay){
   // Generate vector planes as unions of three cosets of a 1D subspace.
   for(let a=1;a<q;a++){const line=[0,a,neg(a)];for(let b=1;b<q;b++){if(line.includes(b))continue;planes.add(key(line.flatMap(x=>[A[1][x],A[1][A[x][b]],A[1][A[x][neg(b)]]])));}}
 }else{
   for(let a=1;a<q;a++)for(let b=a+1;b<q;b++){if(b===neg(a))continue;planes.add(key(range(3).flatMap(i=>range(3).map(j=>A[1][A[M[i][a]][M[j][b]]]))));}
 }
 if(planes.size!==130)throw Error("plane count");
 const anchored=new Set();for(const s of planes){const p=parse(s);if(p.length!==9)throw Error("plane size");for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){const P=p.filter((_,k)=>k!==i&&k!==j);if(!P.includes(0)&&P.includes(1))anchored.add(key(P));}}
 function canon(P){let best=null;for(const a of P)for(const f of F){const k=key(P.map(x=>f[M[x][inv[a]]]));if(best===null||k<best)best=k;}return best;}
 const reps=[...new Set([...anchored].map(s=>canon(parse(s))))].sort().map(parse);
 if(reps.length!==129||anchored.size!==3367||reps.some(p=>!anchored.has(key(p))))throw Error("orbit coverage");
 const rows=[];
 for(const form of ["split","anisotropic"]){
   const norm=(x,y)=>form==="split"?M[x][y]:S[M[x][x]][M[nonsquare][M[y][y]]];
   const dist=(p,r)=>norm(S[Math.floor(p/q)][Math.floor(r/q)],S[p%q][r%q]);
   const anchor=form==="split"?(replay?2*(q+1):q+1):(replay?2*q:q);
   const cell=Array.from({length:q*q},()=>[]);for(let p=0;p<q*q;p++)cell[dist(p,0)*q+dist(p,anchor)].push(p);
   if(cell.some(c=>c.length>2))throw Error("cell bound");
   for(const P of reps){
     const colors=new Map(P.map((x,i)=>[x,i]));
     const C=[0,anchor,...P.flatMap(a=>P.flatMap(b=>cell[a*q+b]))];if(new Set(C).size!==C.length)throw Error("duplicate");
     const n=C.length,bits=range(n).map(i=>1n<<BigInt(i)), idx=new Map(bits.map((b,i)=>[b,i])), pos=new Map(C.map((p,i)=>[p,i]));
     const E=C.map(p=>C.map(r=>colors.get(dist(p,r))??-1));
     const adj=E.map(row=>row.reduce((m,c,i)=>c<0?m:m|bits[i],0n));
     const T=Array.from({length:n},()=>Array(n).fill(-1));
     for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){if(E[i][j]<0)continue;
       if(replay){for(let k=0;k<n;k++)if(E[i][k]===E[i][j]&&E[j][k]===E[i][j]){if(T[i][j]>=0)throw Error("nonunique triangle");T[i][j]=T[j][i]=k;}}
       else{const p=C[i],r=C[j],k=pos.get(q*S[neg(Math.floor(p/q))][Math.floor(r/q)]+S[neg(p%q)][r%q]);if(k!==undefined){if(E[i][k]!==E[i][j]||E[j][k]!==E[i][j])throw Error("triangle completion");T[i][j]=T[j][i]=k;}}
     }
     let nodes=0,leaves=0,maxCapacity=0,bad=[];
     const bitcount=m=>{let count=0;while(m){m&=m-1n;count++;}return count;};
     for(let allow=0;allow<7;allow++){
       const chosen=[0,1];
       function dfs(rem){
         nodes++;const need=17-chosen.length;
         if(!need){const counts=Array(7).fill(0);for(let i=0;i<chosen.length;i++)for(let j=0;j<i;j++)counts[E[chosen[i]][chosen[j]]]++;
           if(counts.includes(0))return;leaves++;const cap=counts.reduce((s,v)=>s+Math.floor(v/18),0);maxCapacity=Math.max(maxCapacity,cap);if(cap>=7)bad.push({counts,sites:chosen.map(i=>C[i])});return;}
         if(bitcount(rem)<need)return;
         let left=rem,order=[],bounds=[],color=0;
         while(left){color++;let av=left;while(av){let b=av&-av,i=idx.get(b);order.push(i);bounds.push(color);left^=b;av=(av^b)&~adj[i];}}
         for(let t=order.length-1;t>=0;t--){if(bounds[t]<need)return;let i=order[t];rem&=~bits[i];let nr=rem&adj[i];for(const j of chosen){let k=T[i][j];if(k>=0&&E[i][j]!==allow)nr&=~bits[k];}chosen.push(i);dfs(nr);chosen.pop();}
       }
       let rem=((1n<<BigInt(n))-1n)&~3n;if(T[0][1]>=0&&E[0][1]!==allow)rem&=~bits[T[0][1]];dfs(rem);
     }
     rows.push({form,palette:P,nodes,leaves,maxCapacity,bad});
   }
 }
 return {replay,planes:planes.size,anchored:anchored.size,reps:reps.length,rows};
}
const primary=census(false), replay=census(true);
if(primary.rows.some((x,i)=>x.form!==replay.rows[i].form||String(x.palette)!==String(replay.rows[i].palette)||x.leaves!==replay.rows[i].leaves||x.maxCapacity!==replay.rows[i].maxCapacity||x.bad.length||replay.rows[i].bad.length))throw Error('replay mismatch');
console.log(JSON.stringify({primary,replay},null,2));
