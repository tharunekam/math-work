function experiment(){
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], sc=([a,b],s)=>[a*s,b*s], norm=([a,b])=>a*a+b*b, gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
 const prod=a=>a.reduce((a,b)=>a*b,1n), ok=(v,msg)=>{if(!v)throw Error(msg)};
 function prime(p){if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true}
 function next(p){while(p%4!==1||!prime(p))p++;return p}
 function factor(p){for(let a=1;a*a<=p;a++){let b=Math.floor(Math.sqrt(p-a*a));if(a*a+b*b===p)return [BigInt(a),BigInt(b)]}throw Error("factor")}
 let configs=[],results=[];
 for(const [h,f] of [[0,0],[1,0],[2,0],[3,0],[4,0],[2,1],[3,1],[4,1],[5,1],[2,2],[3,2],[4,2],[5,2],[3,3],[4,3]]){
  const free=[29,37,41].slice(0,f), groups=[],buf=[];
  let p=1000001;for(let i=0;i<h+Math.max(1,h+1);i++){p=next(p);(i<h?groups:buf).push(p);p+=4}
  const primes=[5,241,13,17,...free,...groups,...buf], Q=prod(primes.map(BigInt)), factors=primes.map(factor);
  // The first two factors have the orientation used in the original 17*26=13*34 identity.
  ok(factors[0].join()==="1,2"&&factors[1].join()==="4,15","seed");
  const Z=(u)=>factors.reduce((a,[x,y],i)=>mul(a,[x,(u&(1<<i))?-y:y]),[1n,0n]);
  const n=2**(h+f+2), conf={h,f,primes,free,groups,buf,n};configs.push(conf);
  // Common exterior mismatch words: all ternary words on free rows, including zero.
  let transport=0,transportNonempty=0,tests=0;
  function visit(i,w){if(i===f){let a=mul([-442n,391n],w)[0],b=mul([442n,-91n],w)[0];tests++;if(a*a===b*b){transport++;if(norm(w)!==1n)transportNonempty++}return}
   visit(i+1,w);let [x,y]=factor(free[i]);visit(i+1,mul(w,[x,y]));visit(i+1,mul(w,[x,-y]))}
  visit(0,[1n,0n]);ok(transport===1&&transportNonempty===0,"transport obstruction");
  for(const control of [false,true]){
   let P=[],layers=new Map(),groupsDiag=new Map(),occ=new Map(),pairs=new Map();
   for(let T=0;T<2**h;T++){const R=prod(groups.filter((_,i)=>T&(1<<i)).map(BigInt));
    for(let c=0;c<2;c++){const s=R*(c===0?17n:13n), choice=(c===0)!==control?[0,3]:[1,2], id=2*T+c;
     for(let v=0;v<2**f;v++)for(let d of choice){const u=d|(v<<4)|(T<<(4+f)),z=sc(Z(u),s);P.push({T,c,id,u,z,s});if(!occ.has(u))occ.set(u,new Set());occ.get(u).add(id)}
    }
   }
   ok(P.length===n&&new Set(P.flatMap(({z})=>[z.join(),sc(z,-1n).join()])).size===2*n,"disjoint");
   let pal=new Set(),g=0n, pinMin=n,pinMax=0,diag=new Set(),witness=new Map(),radius2=0n;
   for(const a of P){
    let pin=new Set();
    if(norm(a.z)>radius2)radius2=norm(a.z);
    for(const b of P){const l=norm([a.z[0]+b.z[0],a.z[1]+b.z[1]]);pal.add(l);pin.add(l);g=gcd(g,l);
     if(a.id===b.id){diag.add(l);if(!layers.has(a.id))layers.set(a.id,new Set());layers.get(a.id).add(l);if(!groupsDiag.has(a.T))groupsDiag.set(a.T,new Set());groupsDiag.get(a.T).add(l);
      if((a.u^b.u)===3){if(!witness.has(a.id))witness.set(a.id,new Set());witness.get(a.id).add(l)}
     }
    }pinMin=Math.min(pinMin,pin.size);pinMax=Math.max(pinMax,pin.size)
   }
   let overlaps=0,layerIntersections=0,maxGroupOverlap=0;for(let T=0;T<2**h;T++){const a=witness.get(2*T),b=witness.get(2*T+1);ok(a.size===1&&b.size===1,"witness");if([...a][0]===[...b][0])overlaps++;
    const inter=[...layers.get(2*T)].filter(x=>layers.get(2*T+1).has(x)).length;layerIntersections+=inter;maxGroupOverlap=Math.max(maxGroupOverlap,inter)
   }
   ok(overlaps===(control?0:2**h),"coupling");
   const groupSum=[...groupsDiag.values()].reduce((s,x)=>s+x.size,0);ok(groupSum===diag.size,"cross-group disjoint");
   const maxWeightedOccupancy=Math.max(...[...occ.values()].map(s=>s.size*2**(f+1)));ok(maxWeightedOccupancy===2**(f+1),"occupancy");
   ok(diag.size>=n/2,"linear obstruction");
   results.push({h,f,control,n,K:pal.size,edges:n*n,diag:diag.size,layerSum:[...layers.values()].reduce((s,x)=>s+x.size,0),layerIntersections,maxGroupOverlap,overlaps,maxWeightedOccupancy,pinMin,pinMax,radius2:String(radius2),Q:String(Q),subperiod:radius2<Q*Q,gcd:String(g),transportTests:tests,transportNonempty});
  }
 }
 return {configs,results}
}
console.log(JSON.stringify(experiment(),null,2));
