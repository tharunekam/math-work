function triangleAudit(){
 const X=150000, groups=new Map(), blocks=[[5,37],[41,197],[401,1009]], all=[];
 for(let p=5;p<=1009;p+=4){let ok=true;for(let q=2;q*q<=p;q++)if(p%q===0){ok=false;break;}if(ok)all.push(p);}
 const roots=new Map(all.map(p=>{for(let x=1;x<p;x++)if((x*x+1)%p===0)return [p,x];throw Error("no root")}));
 const limit=Math.floor(Math.sqrt(X));
 for(let x=-limit;x<=limit;x++){let ymax=Math.floor(Math.sqrt(X-x*x));for(let y=-ymax;y<=ymax;y++){const n=x*x+y*y;if(!n)continue;if(!groups.has(n))groups.set(n,[]);groups.get(n).push([x,y]);}}
 let results=[];
 for(const idx of [[0],[0,1],[1,2],[0,1,2]]){
  let norms=0,vectors=0,triples=0,sharp=0,minimumRatio=null,sharpWitness=null,classes=0;
  for(const [n,pts] of groups){
   const chosen=idx.map(i=>all.find(p=>p>=blocks[i][0]&&p<=blocks[i][1]&&n%p===0));if(chosen.some(p=>!p))continue;
   norms++;vectors+=pts.length;
   const d=chosen.reduce((a,p)=>a*BigInt(p),1n), slots=new Map();
   for(const [x,y] of pts){let s="";for(const p of chosen){let r=roots.get(p);if((x+r*y)%p===0)s+="+";else if((x-r*y)%p===0)s+="-";else throw Error("slot");}
    if(!slots.has(s))slots.set(s,[]);slots.get(s).push([x,y]);}
   classes+=slots.size;
   for(const P of slots.values())for(let a=0;a<P.length;a++)for(let b=a+1;b<P.length;b++)for(let c=b+1;c<P.length;c++){
    let [x,y]=P[a],u=BigInt(P[b][0]-x),v=BigInt(P[b][1]-y),w=BigInt(P[c][0]-x),z=BigInt(P[c][1]-y),D=u*z-v*w;
    if(D===0n||D%(2n*d)!==0n)throw Error("det not nonzero even product");
    let U=u*u+v*v,V=w*w+z*z,W=(u-w)**2n+(v-z)**2n;
    if(4n*BigInt(n)*D*D!==U*V*W||U*V*W<16n*BigInt(n)*d*d)throw Error("circle identity");
    triples++;let ratio=(D<0n?-D:D)/(2n*d);
    if(minimumRatio===null||ratio<BigInt(minimumRatio)){minimumRatio=String(ratio);sharpWitness={n,chosen,points:[P[a],P[b],P[c]],det:String(D)}}
    if(ratio===1n)sharp++;
   }
  }
  results.push({idx,norms,vectors,classes,triples,sharp,minimumRatio,sharpWitness});
 }
 return {X,blocks,results};
}
console.log(JSON.stringify(triangleAudit(),null,2));
