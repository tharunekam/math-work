// Independent direct-coordinate audit (does not import the primary implementation).
function ensure(h,msg){if(!h)throw Error(msg)}
function gcd(a,b){while(b){let t=a%b;a=b;b=t}return a}
function coords(n,A,B,mode,sx,sy){
 const c=[[],[]],h=Math.ceil(2*Math.sqrt(n))+4;
 for(let y=-h;y<=h;y++)for(let x=-h;x<=h;x++){
  let j;
  if(mode<3)j=(mode===0?x+y:mode===1?x:y)&1;
  else{if((x^y)&1)continue;j=(mode===3?x:mode===4?(x+y)/2:(x-y)/2)&1}
  c[j].push({x,y,q:A*sx*x*x+B*sy*y*y});
 }
 return c.map(a=>a.sort((u,v)=>u.q-v.q||u.x-v.x||u.y-v.y).slice(0,n));
}
function directScan(expected){
 let pairs=0,configs=0,collisions=0,strictMinima=0,all=0,maxCollision=0;
 for(const e of expected.rows){
  const {n,A,B}=e;let best=Infinity,win=null;
  for(let mode=0;mode<6;mode++)for(const [sx,sy] of [[1,1],[1,4],[4,1]]){
   const [L,R]=coords(n,A,B,mode,sx,sy),F=new Map();const seen=new Set();
   for(const a of L)for(const b of R){
    const X=Math.abs(a.x-b.x),Y=Math.abs(a.y-b.y);
    const q=A*(a.x*a.x+b.x*b.x-2*a.x*b.x)+B*(a.y*a.y+b.y*b.y-2*a.y*b.y);
    let g=F.get(q);if(!g){g=new Map();F.set(q,g)}
    g.set(X+":"+Y,[X,Y]);pairs++;
   }
   let E=0,W=0;for(const g of F.values()){
    const v=[...g.values()];W+=v.length;E+=v.length*v.length;
    for(let i=0;i<v.length;i++)for(let j=0;j<i;j++){
     let [x,y]=v[i],[X,Y]=v[j];if(x<X){[x,X]=[X,x];[y,Y]=[Y,y]}
     ensure(x>X&&y<Y,"orientation");
     const a=x-X,b=x+X,c=Y-y,d=Y+y;
     ensure(A*a*b===B*c*d,"factorization");
     const B1=gcd(B,a),A1=gcd(A,c),B2=B/B1,A2=A/A1;
     ensure(b%B2===0&&d%A2===0,"allocation");
     ensure(a/B1*(b/B2)===c/A1*(d/A2),"reduced products");collisions++;
    }
   }
   maxCollision=Math.max(maxCollision,E-W);
   configs++;if(F.size<best){best=F.size;win={mode,sx,sy,W,E};strictMinima++}
  }
  ensure(best===e.K&&win.mode===e.mode&&win.sx===e.sx&&win.sy===e.sy&&win.W===e.W&&win.E===e.E,"minimum differs");
  all++;
 }
 return {pairs,configs,collisions,strictMinima,all,maxCollision};
}
function productMoment(){
 let scopes=0,parameterized=0,exact=0;
 for(let H=1;H<=50;H++)for(let J=1;J<=50;J++){
  const h=new Uint32Array(H*J+1);
  for(let a=1;a<=H;a++)for(let b=1;b<=J;b++)h[a*b]++;
  let E=0;for(const n of h)E+=n*n;
  let G=0;const m=Math.min(H,J);
  for(let s=1;s<=m;s++)for(let t=1;t<=m;t++)if(gcd(s,t)===1){const k=Math.max(s,t);G+=Math.floor(H/k)*Math.floor(J/k);parameterized++}
  ensure(E===G&&E<=H*J*(1+2*Math.log(m))+1e-7,"product moment");exact+=E;scopes++;
 }
 return {scopes,parameterized,exact};
}
function bgcd(a,b){while(b!==0n){const t=a%b;a=b;b=t}return a<0n?-a:a}
function inv(a,p){let r=p,s=a%p,t=0n,u=1n;while(s){let q=r/s;[r,s]=[s,r-q*s];[t,u]=[u,t-q*u]}ensure(r===1n,"inverse");return (t%p+p)%p}
function prime(p){if(p<2||p%2===0)return p===2;for(let d=3;d*d<=p;d+=2)if(p%d===0)return false;return true}
function crtAudit(rows){
 let pairs=0,checks=0,primeChecks=0,primes=0,scopes=0;
 for(const e of rows){
  const P=BigInt(e.period),D=BigInt(e.metric),bs=e.blocks;let prod=1n,C=0n,last=0,nonsquare=false;
  const unique=new Set();
  for(const block of bs){
   ensure(block[0][0]>10*last,"block separation");last=block.at(-1)[0];
   for(const [p,u,v,res] of block){
    ensure(prime(p)&&!unique.has(p),"prime uniqueness");unique.add(p);primes++;
    const q=BigInt(p),pp=P/q;prod*=q;
    ensure((D*BigInt(u*u)+BigInt(v*v))%q===0n,"assigned residue");ensure(D%q===BigInt(res),"CRT residue");
    C=(C+BigInt(res)*pp*inv(pp,q))%P;
    if(p%4===3)nonsquare=true;
   }
  }
  ensure(prod===P&&P+C===D&&nonsquare,"independent CRT");
  const palette=new Set();let G=0n;
  for(let x=0;x<e.m;x++)for(let y=0;y<e.r;y++)for(let u=e.m;u<2*e.m;u++)for(let v=e.r;v<2*e.r;v++){
   const q=D*BigInt(x*x+u*u-2*x*u)+BigInt(y*y+v*v-2*y*v);palette.add(q.toString());G=bgcd(G,q);pairs++;
   const g=gcd(u-x,v-y);
   for(const block of bs){let hit=0;for(const [p,a,b] of block)if(a*g===u-x&&b*g===v-y){ensure(q%BigInt(p)===0n,"actual assigned prime");hit++;primeChecks++}
    ensure(hit>0,"mixed pair uncovered");checks++;
   }
  }
  ensure(palette.size===e.K&&G===1n,"palette gcd");
  const H2=D*BigInt((2*e.m-1)**2)+BigInt((2*e.r-1)**2);
  ensure(H2*10n**BigInt(2*e.heightPower)<P*P&&H2*10n**BigInt(2*(e.heightPower+1))>=P*P,"height exact");
  scopes++;
 }
 return {scopes,pairs,checks,primeChecks,primes};
}
function audit(scan,crt){return {scan:directScan(scan),moments:productMoment(),crt:crtAudit(crt)}}
if(typeof require!=="undefined"){const fs=require("fs");console.log(JSON.stringify(audit(JSON.parse(fs.readFileSync("metric-scan.json")),JSON.parse(fs.readFileSync("metric-crt.json"))),null,2))}
