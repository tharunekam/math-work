// Fixed seven ordinary squared lengths of the normalized triangular lattice, plus one globally larger distance.
// Two ordinary anchors have no incident diameter edges. Enumerate every pair of candidate points exactly.
const binaryMode=process.argv.includes("--one-three"),eightTwelve=process.argv.includes("--eight-max-twelve");
const countedSquare=eightTwelve?12:1;
const P=binaryMode?[1,3]:eightTwelve?[1,3,4,7,9,12,13,16]:[1,3,4,7,9,12,13],limit=Number(process.argv[2]||14),maxD=Number(process.argv[3]||11);
const leading=new Set();
const profiles=new Map(),gcd=(a,b)=>b?gcd(b,a%b):a;
function sqfree(t){let a=1;for(let p=2;p*p<=t;p++)while(t%(p*p)===0){a*=p;t/=p*p;}return [a,t];}
function exceed(a,b,c){return a>=0?b>=0||a*a>b*b*c:b>0&&b*b*c>a*a;}
function expose(A){
 const pts=[],seen=new Set;
 for(const b of P)for(const c of P){const x=A+b-c,t=4*A*b-x*x;if(t<0)continue;
  const [u,q]=t?sqfree(t):[0,1];for(const y of t?[u,-u]:[0]){
   const key=[x,y,q].join();if(seen.has(key))continue;seen.add(key);pts.push({x,y,q,short:(b===countedSquare?1:0)+(c===countedSquare?1:0)});
  }
 }
 const n=pts.length,edges=Array.from({length:n},()=>Array(n).fill(null)),groups=new Map();let oldCount=0;
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){
  const u=pts[i],v=pts[j],[f,rad]=sqfree(u.q*v.q),den=4*A;let a=(u.x-v.x)**2+u.y*u.y*u.q+v.y*v.y*v.q,coef=-2*u.y*v.y*f;
  if(rad===1){a+=coef;coef=0;}
  const old=coef===0&&P.includes(a/den);
  if(old){edges[i][j]=edges[j][i]=a/den===countedSquare?"s":"o";oldCount++;continue;}
  if(!exceed(a-P.at(-1)*den,coef,rad))continue;
  const g=gcd(gcd(Math.abs(a),Math.abs(coef)),den),id=[a/g,coef/g,coef?rad:1,den/g].join("/");
  edges[i][j]=edges[j][i]=id;let pool=groups.get(id);if(!pool)groups.set(id,pool=[]);pool.push([j,i]);
 }
 function record(size,d,short,D){if(size<limit)return;if(size===(binaryMode?5:19))leading.add(D);const k=[size,d].join(),v=profiles.get(k);if(!v||(eightTwelve?short>v.short:short<v.short))profiles.set(k,{size,d,short,D});}
 function list(allowed,seed,shortBase,diamBase,checkStart){
  const compat=(a,b)=>{const h=edges[a][b];return h==="s"||h==="o"||h===allowed;};
  const poss=[];for(let i=0;i<n;i++)if(!seed.includes(i)&&seed.every(u=>compat(i,u)))poss.push(i);
  function visit(chosen,candidates,short,d){
   record(2+chosen.length,d,short,allowed);
   if(2+chosen.length+candidates.length<limit)return;
   for(let j=0;j<candidates.length;j++){
    if(2+chosen.length+candidates.length-j<limit)break;
    const i=candidates[j];let ds=pts[i].short,dd=0,first=true;
    for(const k of chosen){const h=edges[k][i];if(h==="s")ds++;if(h===allowed){dd++;if(checkStart&&Math.min(i,k)*n+Math.max(i,k)<checkStart)first=false;}}
    if(!first||d+dd>maxD)continue;
    visit([...chosen,i],candidates.slice(j+1).filter(k=>compat(i,k)),short+ds,d+dd);
   }
  }visit(seed,poss,shortBase,diamBase);
 }
 list("absent",[],Number(A===countedSquare),0,0);
 for(const [D,pairs]of groups)for(const [a,b]of pairs)list(D,[a,b],Number(A===countedSquare)+pts[a].short+pts[b].short,1,a*n+b);
}
for(const A of P)expose(A);
console.log(JSON.stringify({[binaryMode?"five":"nineteen"]:[...leading],profiles:[...profiles.values()].sort((u,v)=>u.size-v.size||u.d-v.d).map(v=>eightTwelve?{size:v.size,d:v.d,maximumSquareTwelve:v.short,D:v.D}:v)},null,2));
