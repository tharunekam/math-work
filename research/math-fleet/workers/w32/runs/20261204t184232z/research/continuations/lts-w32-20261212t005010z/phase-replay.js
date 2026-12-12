function replay(){
const V=[[1,0],[0,1],[-1,0],[0,-1]];
const seeds=[
[[97,101,109,113,137],[0,1,1,0,0],[0,3,3,0,0],[122050609,752746549],[0,3],[3,0],752746573],
[[233,241,257,269,277],[0,1,0,1,0],[0,3,0,3,0],[4221876649,21140654389],[0,3],[3,0],21140654417],
[[373,389,397,401,409],[1,1,0,0,0],[3,3,0,0,0],[20841037537,120071074789],[0,3],[3,0],120071074801],
[[433,449,457,461,509],[1,0,0,1,0],[3,0,0,3,0],[39639269833,226383777589],[0,3],[3,0],226383777601],
[[569,577,593,601,613],[1,1,0,0,0],[3,3,0,0,0],[106942592881,607673332309],[0,3],[3,0],607673332361],
[[677,701,709,733,757],[0,1,1,0,0],[0,3,3,0,0],[247455983329,1306801495669],[0,3],[3,0],1306801495673],
[[677,701,709,733,757],[0,1,1,1,0],[0,3,3,3,0],[261967307473,1306801495669],[3,0],[2,1],1306801495673]
];
const abs=x=>x<0n?-x:x;
const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a};
const eq=(a,b)=>a.every((x,i)=>x===b[i]);
const mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
const norm=x=>x[0]*x[0]+x[1]*x[1];
const conj=x=>[x[0],-x[1]];
const isprime=p=>{if(!Number.isSafeInteger(p)||p<2||p%2===0)return p===2;for(let d=3;d*d<=p;d+=2)if(p%d===0)return false;return true};
const weights=p=>{let Q=p.reduce((a,b)=>a*BigInt(b),1n);return p.map(x=>Q/BigInt(x))};
const val=(p,d)=>{const w=weights(p);return [0,1].map(k=>d.reduce((s,x,j)=>s+w[j]*BigInt(V[x][k]),0n))};
function phase(a,b){let z=mul(b,conj(a)),D=norm(a),g=gcd(gcd(z[0],z[1]),D);return [z[0]/g,z[1]/g,D/g]}
function actual(p,checkDirs){
  if(p.some(x=>x%4!==1||!isprime(x))||new Set(p).size!==p.length)throw Error("prime");
  let g=p.length,n=2**g,w=weights(p),table=p.map((_,i)=>{let t=[];for(let a=0;a<2;a++)for(let b=0;b<2;b++){let x=a-b,y=(a^(i%2))-(b^(i%2)^1);t[V.findIndex(z=>z[0]===x&&z[1]===y)]=[a,b]}return t});
  let pal=new Map(),pins=Array.from({length:n},()=>new Set()),dirs=new Map(),checked=0,edgeCount=0;
  for(let k=0;k<4**g;k++){
    let d=p.map((_,j)=>(k>>(2*j))&3),x=0n,y=0n,a=0,b=0;
    for(let j=0;j<g;j++){x+=w[j]*BigInt(V[d[j]][0]);y+=w[j]*BigInt(V[d[j]][1]);a+=table[j][d[j]][0]*2**j;b+=table[j][d[j]][1]*2**j}
    let D=x*x+y*y;pal.set(D,(pal.get(D)||0)+1);pins[a].add(D);edgeCount++;
    for(let j=0;j<g;j++)if((D-w[j]*w[j])%BigInt(p[j])!==0n)throw Error("local norm");
    if(checkDirs&&x!==0n&&y!==0n){
      let h=gcd(x,y),xx=x/h,yy=y/h;if(xx<0n){xx=-xx;yy=-yy}
      let key=xx+","+yy,neg=d.reduce((s,v,j)=>s+((v+2)%4)*4**j,0),can=Math.min(k,neg);
      if(dirs.has(key)&&dirs.get(key)!==can)throw Error("direction");
      dirs.set(key,can);checked++;
    }
  }
  let hist={};for(let z of pins)hist[z.size]=(hist[z.size]||0)+1;
  return {p,n,K:pal.size,edges:edgeCount,spectrumGcd:[...pal.keys()].reduce(gcd,0n).toString(),maxFiber:Math.max(...pal.values()),pinHistogram:hist,rankTwoWordChecks:checked,distinctRankTwoDirections:dirs.size,labelsWithMultiplicity16:[...pal.values()].filter(x=>x===16).length};
}
const result=[];
for(const [P,d,e,Q,u,v,control] of seeds){
  const F=val(P,d),G=val(P,e),H=val(Q,u),J=val(Q,v);
  if(norm(F)!==norm(G)||norm(H)!==norm(J)||!eq(mul(G,H),mul(F,J)))throw Error("phase coupling");
  const p=[...P,...Q],dd=[...d,...u],ee=[...e,...v],Ffull=val(p,dd),Gfull=val(p,ee);
  if(norm(Ffull)!==norm(Gfull))throw Error("global norm");
  let differences=0;for(let i=0;i<p.length;i++)for(let j=0;j<i;j++)if([1,0,-1,0][(dd[i]-dd[j]+4)%4]!==[1,0,-1,0][(ee[i]-ee[j]+4)%4])differences++;
  if(!differences)throw Error("Gram equivalence");
  const a=actual(p,true),b=actual([...p.slice(0,-1),control],false);
  if(a.K!==2078||b.K!==2080||a.spectrumGcd!=="1"||b.spectrumGcd!=="1"||a.maxFiber!==16||b.maxFiber!==8)throw Error("Python replay mismatch");
  result.push({seed:{P,d,e,Q,u,v,control},phase:phase(F,G).map(String),witness:[Ffull.map(String),Gfull.map(String)],D:norm(Ffull).toString(),gramEntryDifferences:differences,actual:a,control:b});
}
return result;
}
console.log(JSON.stringify(replay(),null,2));
