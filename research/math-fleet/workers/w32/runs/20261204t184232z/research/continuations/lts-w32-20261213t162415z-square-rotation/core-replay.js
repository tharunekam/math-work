function coreReplay(){
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],conj=([a,b])=>[a,-b],N=([a,b])=>a*a+b*b,sub=([a,b],[c,d])=>[a-c,b-d],prod=gs=>gs.reduce(mul,[1,0]),key=d=>{const z=[];for(let i=0;i<d.length;i+=2)z.push([d[i],d[i+1]]);return [z.reduce((s,u)=>s+N(u),0),...z.flatMap((u,j)=>z.slice(0,j).map(v=>mul(v,conj(u))))].join(",")};
 const g0=[[3,2],[4,1],[5,2]],w0=g0.map((g,i)=>mul(prod(g0.filter((_,j)=>i!==j)),conj(g)));
 function embed(word,ws){let x=0,y=0;for(let i=0;i<word.length;i++){const z=mul(word[i],ws[i]);x+=z[0];y+=z[1]}return [x,y]}
 const A=[],B=[];let w=[];function rec(){if(w.length===6){if(w.some(x=>x))(Math.abs(w.reduce((s,x)=>s+x,0))%2?B:A).push(w.slice());return}for(let x=-1;x<=1;x++){w.push(x);rec();w.pop()}}rec();
 const words=[...A,...B],pts=words.map(d=>embed([[d[0],d[1]],[d[2],d[3]],[d[4],d[5]]],w0)),n=A.length,labels=new Map();
 for(let i=0;i<n;i++)for(let j=n;j<2*n;j++){const L=N(sub(pts[i],pts[j])),k=key(words[i].map((x,t)=>x-words[j][t]));if(!labels.has(L))labels.set(L,[]);labels.get(L).push([i,j,k])}
 const diffs=(C,E)=>{const s=new Map();for(const x of C)for(const y of E){const d=sub(x,y);s.set(d.join(","),d)}return s};
 const union=(a,b)=>new Map([...a,...b]);
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
 const cores=new Map();
 for(const [L,edges] of labels){
  const by=new Map();for(const [i,j,k] of edges){if(!by.has(i))by.set(i,[]);if(!by.has(j))by.set(j,[]);by.get(i).push([j,k]);by.get(j).push([i,k])}
  const alive=new Set(by.keys());
  for(;;){const dead=[...alive].filter(i=>new Set(by.get(i).filter(([j])=>alive.has(j)).map(([,k])=>k)).size<2);if(!dead.length)break;for(const i of dead)alive.delete(i)}
  const a=[...alive].filter(i=>i<n).sort((x,y)=>x-y),b=[...alive].filter(i=>i>=n).sort((x,y)=>x-y);
  if(a.length&&b.length){if(a.length!==b.length)throw Error("unbalanced");const ca=a.map(i=>pts[i]),cb=b.map(i=>pts[i]),d0=union(diffs(ca,ca),diffs(cb,cb)),d1=union(diffs(ca,cb),diffs(cb,ca));
   if([...d0.keys()].some(k=>d1.has(k)))throw Error("parity");
   const vals=new Set([...d1.values()].map(N)),g=[...vals].reduce(gcd,0);
   cores.set(L,{n:a.length,K:vals.size,gcd:g,D0:d0.size,D1:d1.size,radius2:Math.max(...[...ca,...cb].map(N)),A:ca,B:cb,Awords:a.map(i=>words[i]),Bwords:b.map(i=>words[i])});
  }
 }
 const isprime=n=>{if(n<2||n%2===0)return n===2;for(let d=3;d*d<=n;d+=2)if(n%d===0)return false;return true};
 function gaussianAfter(x){let p=x+((1-x)%4+4)%4;for(;;p+=4)if(isprime(p)){for(let a=1;a*a<=p;a++){let b=Math.floor(Math.sqrt(p-a*a));if(b>0&&a*a+b*b===p)return [a,b]}throw Error("not split")}}
 const rows=[];
 for(const [L,mode] of [[10309,"near"],[32045,"near"],[12665,"near"],[12665,"separated"],[5065,"near"],[5065,"separated"]]){
  const c=cores.get(L),g1=gaussianAfter(16*c.radius2+1),g2=conj(gaussianAfter(N(g1)+(mode==="near"?4:2000000))),P=N(g1)*N(g2),ws=[mul(g2,conj(g1)),mul(g1,conj(g2))],m=c.n*2,n=m*m/2;
  const d0=[...union(diffs(c.A,c.A),diffs(c.B,c.B)).values()],d1=[...union(diffs(c.A,c.B),diffs(c.B,c.A)).values()];
  const normBig=([x,y])=>BigInt(x)**2n+BigInt(y)**2n;
  const selected=BigInt(P)*BigInt(L),pal=new Set();let otherSelected=0;
  for(const [D,E] of [[d0,d1],[d1,d0]])for(const a of D)for(const b of E){const v=normBig(embed([a,b],ws));pal.add(v);if(v===selected&&N(a)&&N(b))otherSelected++}
  if(otherSelected)throw Error("extra two-slot selected differences");
  const S=[...c.A,...c.B];let radius=0n;for(const a of S)for(const b of S){const r=normBig(embed([a,b],ws));if(r>radius)radius=r}
  const degrees=[c.A.map(x=>c.B.filter(y=>N(sub(x,y))===L).length),c.B.map(x=>c.A.filter(y=>N(sub(x,y))===L).length)];
  const mina=Math.min(...degrees[0]),minb=Math.min(...degrees[1]),maxa=Math.max(...degrees[0]),maxb=Math.max(...degrees[1]);
  const minunit=[2*Math.min(mina,minb),mina+minb],maxunit=[2*Math.max(maxa,maxb),maxa+maxb];
  let g=0n;for(const l of pal)g=gcd(g,l);
  const side=Math.floor(Math.sqrt(2*n))+1,aa=[],bb=[];for(let x=0;x<side;x++)for(let y=0;y<side;y++)((x+y)%2?bb:aa).push([x,y]);
  const grid=new Set();for(const a of aa.slice(0,n))for(const b of bb.slice(0,n))grid.add(N(sub(a,b)));
  const V=2*d0.length*d1.length;
  rows.push({seed_L:L,seed_n:c.n,b:2,mode,n,P:String(P),primes:[N(g1),N(g2)],radius2:String(radius),K:pal.size,gridK:grid.size,gcd:Number(g),min_selected:minunit,max_selected:maxunit,V,vector_replay:V<=3000000,edges:n*n});
 }
 return "{\"cores\":{"+[...cores].map(([k,v])=>JSON.stringify(String(k))+":"+JSON.stringify(v)).join(",")+"},\"products\":"+JSON.stringify(rows)+"}\n";
}
process.stdout.write(coreReplay());
