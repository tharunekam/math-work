function run(){
const pools={small:[[17],[29],[37],[41],[53],[61],[73],[89]],separated:[[17],[29],[101],[109],[1009],[1013],[10009],[10037]],blocks:[[17,29],[37,41],[101,109],[137,149],[1009,1013],[1021,1033],[10009,10037],[10061,10069]]};
const alphabet={line:[[0n,0n],[1n,0n],[2n,0n]],triangle:[[0n,0n],[1n,0n],[0n,1n]]};
const times=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],N=([x,y])=>x*x+y*y;
const add=([x,y],[u,v])=>[x+u,y+v],sub=([x,y],[u,v])=>[x-u,y-v],conj=([x,y])=>[x,-y],zero=[0n,0n],one=[1n,0n],units=[one,[0n,1n],[-1n,0n],[0n,-1n]];
const assert=(x,msg)=>{if(!x)throw Error(msg)};
function factor(p){assert(p>16&&p%4===1,"p");for(let d=2;d*d<=p;d++)assert(p%d!==0,"not prime");for(let x=1;x*x<=p;x++){const y=Math.floor(Math.sqrt(p-x*x));if(x*x+y*y===p)return [BigInt(x),BigInt(y)]}throw Error("no factor")}
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
const canon=v=>v[0]>0n||v[0]===0n&&v[1]>=0n?v.join(","):v.map(x=>-x).join(",");
function evalPalette(A,B,P){let D=new Set(),V=new Set(),mA=[],mB=Array(B.length).fill(0);for(const a of A){let m=0;for(let j=0;j<B.length;j++){const v=sub(a,B[j]),d=N(v);assert(d>0n,"overlap");D.add(d);if(P!==undefined){V.add(canon(v));if(d===P){m++;mB[j]++}}}mA.push(m)}let g=0n,s=0n,t=0n;for(const d of D){g=gcd(g,d);s=BigInt.asUintN(64,s+d);t=BigInt.asUintN(64,t+d*d)}const q=[D.size,Number(g),String(s),String(t)];return P===undefined?q:[q,2*V.size,Math.min(...mA),Math.min(...mB)]}
const rows=[];
for(const [pool,blocks] of Object.entries(pools))for(const [name,C] of Object.entries(alphabet))for(let b=1;b<=(pool==="blocks"?3:4);b++){
 const gs=blocks.slice(0,2*b).map(ps=>ps.map(factor).reduce(times,one));const ws=gs.map((g,j)=>times(units[j%4],gs.reduce((z,h,l)=>times(z,l===j?conj(h):h),one)));const P=N(ws[0]);assert(ws.every(w=>N(w)===P),"norm");
 let A=[],B=[];function visit(j,x,bit){if(j===b){(bit?B:A).push(x);return}for(let a=0;a<3;a++)for(let c=0;c<3;c++)if(a!==c)visit(j+1,add(add(x,times(ws[2*j],C[a])),times(ws[2*j+1],C[c])),bit^Number((c-a+3)%3===2))}
 visit(0,zero,0);const n=A.length;assert(n===B.length&&n===6**b/2&&new Set(A.concat(B).map(v=>v.join(","))).size===2*n,"injective");
 assert(A.concat(B).every(v=>N(v)<P*P),"subperiod");
 const [q,V,a,c]=evalPalette(A,B,P);assert(V===((name==="line"?19:31)**b-(-5)**b)/2&&q[1]===1&&a>=b&&c>=b,"checks");
 const U=A.concat(B).sort((a,b)=>a[0]===b[0]?(a[1]<b[1]?-1:a[1]>b[1]?1:0):a[0]<b[0]?-1:1);const control=evalPalette(U.slice(0,n),U.slice(n));
 const width=Math.ceil(Math.sqrt(2*n)),grid=Array.from({length:2*n},(_,i)=>[BigInt(i%width),BigInt(Math.floor(i/width))]);let ga=grid.filter(v=>(v[0]+v[1])%2n===0n),gb=grid.filter(v=>(v[0]+v[1])%2n!==0n);if(ga.length!==n){ga=grid.slice(0,n);gb=grid.slice(n)}
 rows.push([pool,name,b,n,String(P),q,V,a,c,control,evalPalette(ga,gb)]);
}
return rows
}
console.log(JSON.stringify(run()));
