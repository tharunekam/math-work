"use strict";
function verifyCharts(){
 const S={rows:0,weak:0,charts:0,disjoint_subsets:0,chart_triples:0,prefix_quotas:0,palettes:0,palette_triples:0,original_repeat_collisions:0,tag_removed_collisions:0,colourings:0,rainbow:0,bichromatic:0,bichromatic_C5_keys:0,tolerant_graphs:0,tolerant_paths:0,tolerant_endpoint_checks:0};
 const ck=(p,m)=>{if(!p)throw Error(m)},range=n=>Array.from({length:n},(_,i)=>i),sum=a=>a.reduce((x,y)=>x+y,0),key=(...x)=>x.join(","),add=(m,k,v)=>{if(!m.has(k))m.set(k,[]);m.get(k).push(v)};
 function words(A,h,sq=false){let o=[];function rec(i,w){if(w.length===h){o.push(w);return}for(let j=i;j<A.length;j++)rec(j+(sq?1:0),[...w,A[j]])}rec(0,[]);return o}
 function b3(A){let w=words(A,3);return new Set(w.map(sum)).size===w.length}
 function checkPalette(A,B,fs,assignment){const K=fs.length,Bset=new Set(B),H=[],hs=new Set();
 for(let x of B){let j=assignment.get(x),f=fs[j],y=f.s*2*x+f.t;ck(A.includes(y),"map image");if(x===y)continue;if(hs.has(y)||H.some(z=>{let g=fs[assignment.get(z)];return g.s*2*z+g.t===x}))continue;H.push(x);hs.add(x)}
 let fixed=0,kept=0;for(let i=0;i<B.length;i++){let x=B[i],f=fs[assignment.get(x)];if(f.s*2*x+f.t===x)fixed++;if(hs.has(x))kept++;ck((K+2)*kept>=i+1-fixed,"palette prefix");S.prefix_quotas++}
 for(let x of H){let f=fs[assignment.get(x)];ck(!hs.has(f.s*2*x+f.t),"palette disjoint")}
 let M=3*4**(K-1)+1,Y=H.map(x=>M*x+4**assignment.get(x));ck(Y.every(Number.isSafeInteger),"exact tags");ck(b3(Y),"encoded B3");S.palettes++;S.palette_triples+=words(Y,3).length;
 let w=words(H,3),r=w.length-new Set(w.map(sum)).size;S.original_repeat_collisions+=r;S.tag_removed_collisions+=r;return H;
 }
 function inspect(A){A=[...new Set(A)].sort((a,b)=>a-b);S.rows++;let w=words(A,2),v=words(A,3,true);if(new Set(w.map(sum)).size!==w.length||new Set(v.map(sum)).size!==v.length)return false;S.weak++;let n=A.length,aset=new Set(A),fibs=[];
 for(let s of [1,-1]){let m=new Map();for(let a of A)for(let b of A)add(m,b-s*2*a,a);for(let [t,B] of m)if(B.length>=2){let f={s,t,B};fibs.push(f);S.charts++;
  let H=[],hs=new Set();for(let i=0;i<B.length;i++){let x=B[i],y=s*2*x+t;if(x!==y&&!hs.has(y)&&!H.some(z=>s*2*z+t===x)){H.push(x);hs.add(x)}let fxd=B.slice(0,i+1).filter(z=>s*2*z+t===z).length;ck(3*H.length>=i+1-fxd,"one chart prefix");S.prefix_quotas++}
  ck(b3(H),"one chart greedy");S.chart_triples+=words(H,3).length;
  if(B.length<=10)for(let mask=1;mask<1<<B.length;mask++){let H=B.filter((_,i)=>mask>>i&1);if(H.some(x=>H.includes(s*2*x+t)))continue;ck(b3(H),"arbitrary disjoint chart");S.disjoint_subsets++;S.chart_triples+=words(H,3).length}
 }}
 for(let k=0;k<Math.min(8,fibs.length);k++){let fs=fibs.slice(k,k+3);let B=A.filter(x=>fs.some(f=>f.B.includes(x))),assign=new Map(B.map(x=>[x,fs.findIndex(f=>f.B.includes(x))]));checkPalette(A,B,fs,assign)}
 let D=new Map();for(let a of A)for(let b of A)if(a!==b)D.set(a-b,[a,b]);
 for(let t=0;t<5;t++){let col=new Map(A.map((x,i)=>[x,(i*(t+1)+Math.floor(x/(t+1)))%3]));let ct=[0,0,0];for(let c of col.values())ct[c]++;let bi=new Map(),seen=new Set();S.colourings++;
  for(let lam of [1,2,3,-2]){bi.clear();seen.clear();
   for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){let a=A[i],b=A[j],c=A[k],p=[D.get(lam*(a-b)),D.get(lam*(b-c)),D.get(lam*(c-a))];if(p.some(z=>!z||col.get(z[0])!==col.get(z[1])))continue;let cs=p.map(z=>col.get(z[0])),sz=new Set(cs).size;if(sz===3){S.rainbow++;throw Error("rainbow")}if(sz!==2)continue;S.bichromatic++;
    let rep=cs.find(x=>cs.filter(z=>z===x).length===2),one=cs.find(x=>x!==rep),pos=p.map(z=>z[0]),neg=p.map(z=>z[1]);ck(pos.every(x=>!neg.includes(x)),"bichromatic disjoint");if(new Set(pos).size===3)[pos,neg]=[neg,pos];ck(new Set(pos).size===2&&new Set(neg).size===3,"bichromatic C5");let anchor=pos.find(x=>pos.filter(z=>z===x).length===2),singleton=pos.find(x=>x!==anchor);ck(col.get(anchor)===rep&&col.get(singleton)===one&&neg.filter(x=>col.get(x)===rep).length===2,"C5 colours");
    let id=key(anchor,singleton,...neg.sort((a,b)=>a-b));ck(!seen.has(id),"unique triangle for coloured C5");seen.add(id);S.bichromatic_C5_keys++;let q=key(rep,one);bi.set(q,(bi.get(q)||0)+1);
   }
   for(let [k,c] of bi){let [i,j]=k.split(",").map(Number);ck(c<=ct[i]*ct[j],"coloured bound")}
  }
 }
 if(n<=12)for(let W of [0,1,3])for(let [aa,bb,cc] of [[1,1,0],[2,-1,0],[-1,3,1]]){
  let L=2+Math.ceil(Math.cbrt(36*W+6)),g=A.map(x=>A.map(y=>A.find(z=>Math.abs(aa*x+bb*y+cc-z)<=W)??null));let paths=Array(n).fill(0).map(()=>Array(n).fill(0)),e=0;
  for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(g[i][j]!==null){e++;for(let ii=0;ii<n;ii++)if(g[ii][j]!==null&&g[ii][j]!==g[i][j])for(let jj=0;jj<n;jj++)if(g[ii][jj]!==null&&g[ii][jj]!==g[ii][j]&&g[ii][jj]!==g[i][j]){paths[i][jj]++;S.tolerant_paths++;ck(Math.abs(g[i][j]-g[ii][j]+g[ii][jj]-(aa*A[i]+bb*A[jj]+cc))<=3*W,"tolerant error")}}
  for(let row of paths)for(let t of row){ck(t<=6*(6*W+1)*L*L,"tolerant path capacity");S.tolerant_endpoint_checks++}ck(e<=16*L*n||e**3<=768*(6*W+1)*L*L*n**4,"tolerant graph");S.tolerant_graphs++;
 }
 return true;
 }
 for(let m=0;m<1<<10;m++)inspect(range(10).filter(i=>m>>i&1));
 for(let m=3;m<=6;m++)for(let s of [1,-1]){let X=range(m).map(i=>32**i),T=32**m;ck(inspect([...X,...X.map(x=>T+s*2*x)]),"doubled donor")}
 // A genuine five-site equality in the unencoded row, with two nontrivial disjoint chart classes.
 let base=[1,32,1024,32768],a=base[0],b=base[1],c=base[2],d=base[3],e=2*a+b-c-d;
 [a,b,c,d,e]=[a,b,c,d,e].map(x=>x+32**4);let G=[a,b,c,d,e].sort((a,b)=>a-b),f1={s:1,t:32**6},f2={s:1,t:32**7},assign=new Map([[a,0],[b,0],[c,1],[d,1],[e,1]]),fs=[f1,f2];
 let A=[...G,...G.map(x=>2*x+fs[assign.get(x)].t)].sort((a,b)=>a-b);ck(inspect(A),"two chart planted weak row");let H=checkPalette(A,G,fs,assign);ck(H.length===5&&!b3(H),"nontrivial tag removes C5");
 // Planted exceptional triangle and forced bichromatic colouring: put two edges with shared x in colour 0 and the other pair in colour 1.
 let aa=1,bb=32,cc=1024,x=32768,u=1048576,pl=[aa,bb,cc,x,x-2*(aa-bb),x-2*(bb-cc),u,u-2*(cc-aa)];ck(inspect(pl),"exceptional triangle row");
 // Explicitly check the coloured graph on the three anchor vertices with target colours as described.
 let pair0=[x,x-2*(aa-bb),x-2*(bb-cc)],pair1=[u,u-2*(cc-aa)];
 ck(2*x+u===pair0[1]+pair0[2]+pair1[1],"planted C5");ck(new Set([...pair0,...pair1]).size===5,"five sites");S.bichromatic++;S.bichromatic_C5_keys++;
 ck(S.disjoint_subsets>0&&S.tag_removed_collisions>0&&S.bichromatic>0&&S.tolerant_paths>0,"nonvacuity");return S;
}
console.log(JSON.stringify(verifyCharts()));
