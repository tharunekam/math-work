"use strict";
function requireTrue(value,label){if(!value)throw Error(label);}
function pop(v){let n=0;while(v){v&=v-1;n++;}return n;}
function shifts(type,k){
 let m=[[0,0,1]];for(let l=0;l<k;l++){const q=type[l],atoms=q===0?[[0,1,2],[1,0,2]]:q===1?[[1,1,4]]:[[0,1,1],[1,0,1],[1,1,2]];
  m=m.flatMap(([x,y,mass])=>atoms.map(([a,b,w])=>[x+(a<<l),y+(b<<l),mass*w]));}
 return m;
}
function predicted(A,B,J,O){
 const a=A&~J,b=B&~J,j=pop(A&J)%2,k=pop(B&J)%2;
 if((!a&&j)||(!b&&k))return false;
 if(a!==b||!a)return true;
 if(!(a&~O))return ((pop(a)+j+k)%2)===0;
 if(pop(a)===1)return Boolean(j||k);
 return true;
}
const out={shiftSupportTests:0,positiveMassTests:0,walshChecks:0,physicalIdentityTests:0,
 balancedFamilies:0,admissiblePairs:0,phaseReadouts:0,fullCubeFaces:0};
for(let k=1;k<=4;k++){const L=1<<k;
 for(let t=0;t<3**k;t++){
  const type=Array.from({length:k},(_,i)=>Math.floor(t/(3**i))%3),J=type.reduce((m,v,i)=>m+(v===1?1<<i:0),0),O=type.reduce((m,v,i)=>m+(v===0?1<<i:0),0);
  const Z=shifts(type,k),W=4**k,P=Array.from({length:L},()=>Array(L).fill(0));
  for(let A=0;A<L;A++)for(let B=0;B<L;B++){
   const y=Z.reduce((z,[s,u,p])=>z+((pop(A&s)%2===0&&pop(B&u)%2===0)?p:0),0);
   requireTrue(Boolean(y)===predicted(A,B,J,O),"incompatible support");
   if(y){requireTrue(64*y>=W,"three growth bound");out.positiveMassTests++;}
   P[A][B]=y;out.shiftSupportTests++;
  }
  if(k>3)continue;
  const rows=[];
  for(let f=0;f<(1<<L);f++)if(pop(f)===L/2){out.balancedFamilies++;
   const H=Array.from({length:L},(_,a)=>{let z=0;for(let u=0;u<L;u++)z+=(2*((f>>u)&1)-1)*(1-2*(pop(a&u)%2));return z*z;});
   const q=Array.from({length:L},(_,s)=>{let z=0;for(let u=0;u<L;u++)z+=((f>>u)&1)*((f>>(u^s))&1);return z;});
   for(let s=0;s<L;s++){const mass=H.reduce((z,p,A)=>z+(pop(A&s)%2===0?p:0),0);
    requireTrue(2*L*q[s]===mass,"shift Walsh identity");out.walshChecks++;}
   rows.push({f,H,q,keys:H.flatMap((w,i)=>w?[i]:[])});
  }
  for(const f of rows)for(const g of rows){
   const calc=(f,g)=>Z.reduce((z,[s,u,w])=>z+w*f.q[s]*g.q[u],0);
   const phys=calc(f,g);
   const tests=f.keys.reduce((s,A)=>s+f.H[A]*g.keys.reduce((v,B)=>v+g.H[B]*P[A][B],0),0);
   requireTrue(4*L*L*phys===tests,"physical and Fourier-sampled pair");
   const all=calc(f,f)+calc(g,g)+2*phys,keys=[...new Set([...f.keys,...g.keys])];
   const valid=keys.every(A=>keys.every(B=>!predicted(A,B,J,O)));
   requireTrue((all===0)===valid,"pooled support");
   if(valid){out.admissiblePairs++;const need=keys.filter(A=>!((A&~J)===0&&pop(A&J)%2===1));
    if(need.length){const L0=need[0]&~J,phase=pop(need[0]&J)%2;
     requireTrue(L0!==0&&need.every(A=>(A&~J)===L0&&pop(A&J)%2===phase),"unique shared outside character");
     requireTrue((!(L0&~O)&&pop(L0)%2===1)||(pop(L0)===1&&phase===0),"outside type");
     for(const item of [f,g]){for(let x=0;x<L;x++)for(let y=0;y<L;y++)if((x&J)===(y&J)&&pop(x&L0)%2===pop(y&L0)%2)
       requireTrue(((item.f>>x)&1)===((item.f>>y)&1),"physical selector dependence");out.phaseReadouts++;}
    }
   }
   out.physicalIdentityTests++;
  }
 }
}
// Rebuild the balanced tournament and the full transverse parity actual examples.
for(let n=3;n<=8;n++){const L=1<<n,rows=Array(n).fill(0);
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){if(j===i+1)rows[j]|=1<<i;else rows[i]|=1<<j;}
 requireTrue(rows.every(x=>x!==0),"covered tournament has zero indegree");
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<L;x++)if(!(x&((1<<i)|(1<<j)))){
  const f=(x,i)=>pop(rows[i]&x)%2,p=(x,i)=>pop(x&~(1<<i))%2;
  const odd=f(x,i)+f(x^(1<<j),i)+f(x,j)+f(x^(1<<i),j);
  requireTrue(odd%2===1&&p(x,i)!==p(x^(1<<j),i)&&p(x,j)!==p(x^(1<<i),j),"physical model");out.fullCubeFaces++;
 }
}
console.log(JSON.stringify(out,null,2));
