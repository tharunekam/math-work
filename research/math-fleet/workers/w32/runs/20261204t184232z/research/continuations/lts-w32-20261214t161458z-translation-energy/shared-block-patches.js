// Research-only, exact shared-direction two-block patches.
function run(){
 const N=([x,y])=>x*x-x*y+y*y,N2=([x,y])=>((2n*x-y)**2n+3n*y*y)/4n;
 const add=(a,b)=>a.map((x,i)=>x+b[i]),sub=(a,b)=>a.map((x,i)=>x-b[i]),sc=(a,k)=>a.map(x=>x*k),cj=([x,y])=>[x-y,-y],mul=([x,y],[s,t])=>[x*s-y*t,x*t+y*s-y*t],key=a=>a.join(','),abs=x=>x<0n?-x:x,gcd=(a,b)=>b?gcd(b,a%b):abs(a),mod=(a,p)=>(a%p+p)%p;
 function factor(p){for(let x=1n;x<=2n*p;x++)for(let y=1n;y<=2n*p;y++){let n=N([x,y]);if(n===p)return [x,y];if(y>2n*x&&n>p)break}throw Error('prime factor')}
 function split(p){let a=0n;while(mod(a*a+a+1n,p)!==0n)a++;return [a,mod(-1n-a,p)]}
 function strict(z,p){let [a,b]=split(p),x=mod(z[0]+a*z[1],p),y=mod(z[0]+b*z[1],p);return (x===0n)!==(y===0n)}
 function allowedIdx(t,ok,mode){let T=12*t;let a=Array.from({length:2*T+1},(_,i)=>i-T).filter(ok);
  let close=a.slice().sort((x,y)=>Math.abs(x)-Math.abs(y)||x-y).slice(0,t).sort((x,y)=>x-y);if(close.length<t)throw Error('not enough indices');
  if(mode==='nearest')return close;
  let set=new Set(a),best=null,cost=Infinity;for(let d=1;d<=12;d++)for(let x of a){let z=Array.from({length:t},(_,i)=>x+i*d);if(z.every(y=>set.has(y))){let c=1000*Math.max(...z.map(Math.abs))+z.reduce((s,x)=>s+Math.abs(x),0);if(c<cost){cost=c;best=z}}}return best||close;
 }
 const pools=[[[13,19],[109,127]],[[31,37],[199,211]],[[7,13,19,31],[109,127,139]],[[19,37,43],[241,271,277]]];
 const out=[],totals={cases:0,edges:0,primitive:0,subperiod:0,supportChecks:0,sharedImprovements:0};
 for(let [p1,p2] of pools){
  const P=p1.map(BigInt),Q=p2.map(BigInt),a=P.map(factor).reduce(mul,[1n,0n]),b=Q.map(factor).reduce(mul,[1n,0n]),p=N(a),q=N(b),period=p*q;
  let tags=[[a,b],[a,cj(b)],[cj(a),b],[cj(a),cj(b)]];
  for(let t of [3,5,8,10])for(let c of [1n]){
   let base=tags.map(([x,y])=>sc(mul(x,y),c));
   let okI=i=>tags.every(([x,y],k)=>P.every(z=>strict(add(base[k],sc(x,q*BigInt(i))),z)));
   let okJ=j=>tags.every(([x,y],k)=>Q.every(z=>strict(add(base[k],sc(y,p*BigInt(j))),z)));
   let mask=[];
   for(let i=-2*t;i<=2*t;i++)for(let j=-2*t;j<=2*t;j++){let z=[BigInt(i),BigInt(j)];if(N(z)>0n&&gcd(N(z),period)===1n)mask.push(z)}
   mask.sort((x,y)=>N(x)<N(y)?-1:N(x)>N(y)?1:x[0]<y[0]?-1:x[0]>y[0]?1:x[1]<y[1]?-1:1);
   let controlK=null;
   for(let mode of ['compact','nearest','progression']){
    let I=mode==='compact'?[]:allowedIdx(t,okI,mode),J=mode==='compact'?[]:allowedIdx(t,okJ,mode);
    let pts=tags.map(([x,y],k)=>mode==='compact'?mask.slice(0,t*t).map(z=>mul(mul(x,y),z)):I.flatMap(i=>J.map(j=>add(base[k],add(sc(x,q*BigInt(i)),sc(y,p*BigInt(j)))))));
    if(pts.some(z=>z.length!==t*t)||new Set(pts.flat().map(key)).size!==4*t*t)throw Error('size or overlap');
    for(let z of pts.flat())if(!P.concat(Q).every(pr=>strict(z,pr)))throw Error('strictness');
    let all=new Set(),replay=new Set(),g=0n,R2=0n,support=[0,0],pairData=[];
    for(let z of pts.flat())if(N(z)>R2)R2=N(z);
    for(let [i,j] of [[0,1],[0,2],[3,1],[3,2]]){
     let common=(i===0&&j===1)||(i===3&&j===2)?p:q,other=common===p?q:p;
     let Ls=new Set(),Ds=new Set();
     for(let x of pts[i])for(let y of pts[j]){let d=sub(x,y),L=N(d);if(L<=0n||L!==N2(d)||L%common!==0n||gcd(L,other)!==1n)throw Error('mixed support');g=gcd(g,L);all.add(L);Ls.add(L);Ds.add(key(d));replay.add(N2(d));support[common===p?0:1]++;totals.supportChecks++;}
     pairData.push({i,j,K:Ls.size,distinctVectors:Ds.size,common:common.toString()});
    }
    if(replay.size!==all.size)throw Error('palette replay');
    if(mode==='compact')controlK=all.size;else totals.sharedImprovements+=+(all.size<controlK);
    let row={p1,p2,p:p.toString(),q:q.toString(),t,mode,I,J,n:2*t*t,K:all.size,controlK,R2:R2.toString(),period:period.toString(),subperiod:R2<period*period,relativeRadius:Math.sqrt(Number(R2))/Number(period),primitive:g===1n,gcd:g.toString(),support,pairData};
    if(t===3&&mode==='progression'&&p1[0]===13){row.A=pts[0].concat(pts[3]).map(z=>z.map(String));row.B=pts[1].concat(pts[2]).map(z=>z.map(String))}
    out.push(row);totals.cases++;totals.edges+=4*t**4;totals.primitive+=+(g===1n);totals.subperiod+=+(R2<period*period);
   }
  }
 }
 return {classification:'RESEARCH_ONLY',totals,out}
}
if(typeof module!=='undefined')module.exports=run;
if(typeof require!=='undefined'&&typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
