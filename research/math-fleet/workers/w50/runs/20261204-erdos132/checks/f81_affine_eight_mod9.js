function run(replay=false){
 const q=81,R=n=>Array.from({length:n},(_,i)=>i), digits=a=>R(4).map(i=>Math.floor(a/3**i)%3), enc=v=>v.reduce((s,x,i)=>s+((x%3+3)%3)*3**i,0);
 const D=R(q).map(digits),add=(a,b)=>enc(D[a].map((x,i)=>x+D[b][i])),neg=a=>enc(D[a].map(x=>-x));
 function integralProd(a,b){let w=Array(7).fill(0);for(let i=0;i<4;i++)for(let j=0;j<4;j++)w[i+j]+=a[i]*b[j];for(let i=6;i>=4;i--){w[i-4]+=w[i];w[i-3]-=w[i];}return w.slice(0,4);}
 function prod(a,b){if(!replay)return enc(integralProd(D[a],D[b]));let z=a,r=0;for(const x of D[b]){for(let j=0;j<x;j++)r=add(r,z);const [u,v,w,t]=D[z];z=enc([t,u-t,v,w]);}return r;}
 const M=R(q).map(a=>R(q).map(b=>prod(a,b))),A=R(q).map(a=>R(q).map(b=>add(a,b))),S=R(q).map(a=>R(q).map(b=>add(a,neg(b)))),inv=R(q).map(a=>M[a].indexOf(1));
 if(inv.slice(1).some(i=>i<0))throw Error("not field");
 const c=R(q).slice(1).find(a=>!R(q).some(x=>M[x][x]===a));
 const F=[R(q)];for(let i=0;i<3;i++)F.push(F[i].map(x=>M[M[x][x]][x]));
 const pow=(a,n)=>{let r=1;while(n--)r=M[r][a];return r;},key=a=>a.slice().sort((x,y)=>x-y).join(","),parse=s=>s.split(",").map(Number);
 const planes=new Set();for(let a=1;a<q;a++)for(let b=1;b<q;b++){if(b===a||b===neg(a))continue;planes.add(key(R(3).flatMap(i=>R(3).map(j=>A[1][A[M[i][a]][M[j][b]]]))));}
 if(planes.size!==130)throw Error("planes");
 const anchored=new Set();for(const s of planes){const p=parse(s);for(let i=0;i<9;i++){const P=p.filter((_,j)=>j!==i);if(P.includes(1)&&!P.includes(0))anchored.add(key(P));}}
 const canon=P=>{let best=null;for(const a of P)for(const f of F){let k=key(P.map(x=>f[M[x][inv[a]]]));if(best===null||k<best)best=k;}return best;};
 const reps=[...new Set([...anchored].map(s=>canon(parse(s))))].sort().map(parse);
 if(reps.length!==36||anchored.size!==949)throw Error("inventory");
 const subfield=R(q).slice(1).filter(x=>pow(x,9)===x),rows=[];
 for(const form of ["split","anisotropic"]){
   const norm=(x,y)=>form==="split"?M[x][y]:S[M[x][x]][M[c][M[y][y]]],dist=(p,r)=>norm(S[Math.floor(p/q)][Math.floor(r/q)],S[p%q][r%q]);
   const anchor=form==="split"?q+1:q;
   for(const P of reps){if(form==="split"&&key(P)===key(subfield)){rows.push({form,palette:P,status:"unresolved_subfield"});continue;}
     const pal=new Set(P),C=R(q*q).filter(p=>pal.has(dist(p,0))&&pal.has(dist(p,anchor))&&!(replay?dist(p,0)===1&&dist(p,anchor)===1:p===2*anchor));
     // With fixed unit anchors the third vertex of a monochromatic triangle is 2*anchor.
     const groups=[];
     for(const p of C){let g=groups.find(g=>g.every(r=>!pal.has(dist(p,r))));if(g)g.push(p);else groups.push([p]);}
     if(groups.flat().length!==C.length||new Set(groups.flat()).size!==C.length||groups.some(g=>g.some((p,i)=>g.slice(0,i).some(r=>pal.has(dist(p,r))))))throw Error("invalid coloring");
     if(groups.length>14)throw Error("root bound not closed");
     rows.push({form,palette:P,status:"excluded",candidateCount:C.length,groups});
   }
 }
 // A residue one-rare example in the split F81 chart, supported on the F9 norm plane.
 const xs=[71,4,26,56,20,55,16,80,10,64,8,76,63,18,47,7,79],ys=xs.map(x=>pow(x,9)),P=[1,2,42,43,44,75,76,77],hist=Array(8).fill(0),equations=new Map(),triangleCount=0;
 for(let i=0;i<17;i++)for(let j=i+1;j<17;j++){
   const x=S[xs[i]][xs[j]],y=S[ys[i]][ys[j]],r=M[x][y];if(!P.includes(r))throw Error("norm");hist[P.indexOf(r)]++;
   const u=D[xs[i]].map((a,k)=>a-D[xs[j]][k]),v=D[ys[i]].map((a,k)=>a-D[ys[j]][k]),w=integralProd(u,v),rhs=D[r].map((a,k)=>a-w[k]);if(rhs.some(a=>a%3))throw Error("carry");
   const row=Array(43).fill(0);row[2*i]=y;row[2*j]=neg(y);row[2*i+1]=x;row[2*j+1]=neg(x);row[34+P.indexOf(r)]=2;row[42]=enc(rhs.map(a=>a/3));equations.set(`${i},${j}`,row);
   for(let k=j+1;k<17;k++){const d1=M[S[xs[i]][xs[k]]][S[ys[i]][ys[k]]],d2=M[S[xs[j]][xs[k]]][S[ys[j]][ys[k]]];if(r===d1&&r===d2)triangleCount++;}
 }
 if(triangleCount!==0||hist.filter(v=>v<=17).length!==1||hist.reduce((s,v)=>s+v,0)!==136)throw Error("not a residue example");
 // Sparse left-nullspace certificate independently obtained by exact row elimination.
 const coeff=[[0,1,44],[0,2,2],[0,3,76],[0,4,44],[0,5,1],[0,7,2],[0,8,1],[0,10,1],[1,4,75],[1,5,76],[1,7,2],[1,8,77],[1,10,44],[2,3,1],[2,5,2],[2,7,44],[2,8,2],[2,10,1]];
 const combination=Array(43).fill(0);for(const [i,j,a] of coeff){const row=equations.get(`${i},${j}`);for(let k=0;k<43;k++)combination[k]=A[combination[k]][M[a][row[k]]];}
 if(combination.slice(0,42).some(Boolean)||combination[42]!==2)throw Error("invalid certificate");
 return {replay,anchored:anchored.size,reps:reps.length,rows,mod9:{xs,ys,palette:P,hist,triangleCount,capacity:hist.reduce((s,v)=>s+Math.floor(v/18),0),coeff,combination}};
}
const primary=run(false),replay=run(true);
if(JSON.stringify(primary.rows)!==JSON.stringify(replay.rows)||JSON.stringify(primary.mod9)!==JSON.stringify(replay.mod9))throw Error('replay mismatch');
console.log(JSON.stringify({primary,replay},null,2));
