// Independent physical-coordinate projection screen. No lift or block-uniqueness assumption.
function independent(){
 const m=x=>(x%3+3)%3;
 const dec=(n,k)=>Array.from({length:k},(_,i)=>Math.floor(n/3**i)%3);
 const enc=x=>x.reduce((a,b,i)=>a+3**i*m(b),0);
 const A5=Array.from({length:243},(_,i)=>dec(i,5)),A2=Array.from({length:9},(_,i)=>dec(i,2));
 const g=v=>[v[0],m(v[0]+v[1]),m(v[1]+v[2]),v[3],m(v[3]+v[4])];
 const d5=A5.map(v=>A5.map(w=>enc(v.map((x,i)=>x-w[i]))));
 const pairs=[];for(let u=0;u<243;u++){let v=A5[u];if(!v[0]&&!v[3])continue;let b=enc(g(v)),c=enc(g(g(v)));if(u<Math.min(b,c))pairs.push([u,b,c])}
 if(pairs.length!==72)throw Error('orbits');
 const reps=[[1,4,16,27,108,432,28,112,448],[1,4,16,27,108,432,57,228,642],[1,4,16,27,108,432,60,240,636],[1,4,16,27,108,432,68,236,647],[1,4,16,27,108,432,149,317,485]];
 const dirs=[1,3,4,7],key=x=>[...x].sort((a,b)=>a-b).join(','), lab=x=>A5[x][0]+3*A5[x][3];
 const proj=x=>{const a=A5[x];return enc([a[0],a[1],a[3],a[4]])};
 const add=(x,y)=>enc(A2[x].map((a,i)=>a+A2[y][i])),neg=x=>add(x,x),diff=(x,y)=>add(x,neg(y)),parallel=(x,y)=>x===y||x===neg(y);
 const act=(M,x)=>enc([M[0]*A2[x][0]+M[1]*A2[x][1],M[2]*A2[x][0]+M[3]*A2[x][1]]);
 const mats=[];for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)for(let d=0;d<3;d++)if(m(a*d-b*c))mats.push([a,b,c,d]);
 const table=[];
 for(const [r,rep] of reps.entries())for(const t of dirs){
 const [a,b]=A2[t],M=[b,-a,a?1:0,a?0:1];
 const aa=rep.map(x=>{let v=dec(x,6),u=[0,1,2].map(i=>act(M,enc([v[i],v[i+3]])));return enc([u[0]%3,u[1]%3,u[2]%3,Math.floor(u[0]/3),Math.floor(u[1]/3)])});
 const valid=new Set();let total=0;
 for(let i=0;i<72;i++)for(let j=i+1;j<72;j++)for(let k=j+1;k<72;k++){
 total++;let B=pairs[i].concat(pairs[j],pairs[k]),L=[lab(B[0]),lab(B[3]),lab(B[6])];if(new Set(L).size!==3||new Set(B.map(proj)).size!==9)continue;
 let h=new Uint8Array(243), good=true;for(let a of aa)for(let b of B)h[d5[a][b]]++;
 if(h.some(x=>x===2||x>3))continue;
 for(let w=0;w<243;w++)if(h[w]===3){let sum=[0,0,0,0];for(let a of aa)for(let b of B)if(d5[a][b]===w){let p=dec(proj(a),4);sum=sum.map((x,i)=>m(x+p[i]))}if(sum.every(x=>!x)){good=false;break}}
 if(good)valid.add(key(L));
 }
 if(total!==59640)throw Error('domain size');
 table.push({r:[0,1,2,3,6][r],t,repLabels:key([lab(rep[0]%243),lab(rep[3]%243),lab(rep[6]%243)]),M,valid});
 }
 const triples=[];for(let a=1;a<=8;a++)for(let b=a+1;b<=8;b++)for(let c=b+1;c<=8;c++)triples.push([a,b,c]);
 const double=[];for(let i=0;i<56;i++)for(let j=i;j<56;j++){let c=Array(9).fill(0);for(let x of triples[i].concat(triples[j]))c[x]++;if(dirs.every(l=>c[l]+c[neg(l)]<=3))double.push({T:[triples[i],triples[j]],c})}
 const S=[0,1,3,4],C=S.map(()=>Array(9).fill(0)),rows=[];
 const mp=new Map();for(const x of double){let k=x.c.join(',');if(!mp.has(k))mp.set(k,[]);mp.get(k).push(x.T)}
 const columns=dirs.map(l=>{let out=[];for(let a=0;a<4;a++)for(let b=a+1;b<4;b++)if(parallel(diff(S[a],S[b]),l))for(let c=0;c<4;c++)for(let d=c+1;d<4;d++)if(parallel(diff(S[c],S[d]),l))for(let x of [1,2])for(let y of [1,2]){let p=[0,0,0,0],q=[0,0,0,0];p[a]=x;p[b]=3-x;q[c]=y;q[d]=3-y;if(p.every((v,i)=>v+q[i]<=3))out.push({l,p,q})}return out});
 for(const a of columns[0])for(const b of columns[1])for(const c of columns[2])for(const d of columns[3]){
 let P=[a,b,c,d];if(!S.every((_,i)=>P.reduce((s,r)=>s+r.p[i]+r.q[i],0)===6))continue;
 for(const r of P)for(let i=0;i<4;i++){C[i][r.l]=r.p[i];C[i][neg(r.l)]=r.q[i]}
 const D=C.map(c=>mp.get(c.join(','))||[]);if(D.some(x=>x.length!==1))throw Error('decomposition');rows.push(D.map(x=>x[0]));
 }
 function possible(A,B,t){for(const M of mats){let a=key(A.map(x=>act(M,x))),d=act(M,t);for(const row of table){if(row.repLabels!==a||!parallel(row.t,d))continue;let b=key(B.map(x=>act(row.M,act(M,x))));if(row.valid.has(b))return true}}return false}
 let keep=0,failed=[];for(const p of rows){let ok=true;outer:for(let i=0;i<4;i++)for(let j=0;j<4;j++)if(i!==j)for(let A of p[i])for(let B of p[j])if(!possible(A,B,diff(S[i],S[j]))){failed.push({p,i,j,A,B});ok=false;break outer}if(ok)keep++}
 if(rows.length!==32||keep!==0)throw Error('unexpected result');
 return {table:table.map(x=>({class:x.r,t:x.t,repLabels:x.repLabels,valid:[...x.valid].sort()})),patterns:rows.length,keep,failed}
}
console.log(JSON.stringify(independent(),null,2));
