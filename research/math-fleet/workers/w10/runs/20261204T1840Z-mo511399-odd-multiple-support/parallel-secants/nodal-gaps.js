function nodalControls(H,cap=100000){
 function gcd(a,b){while(b){const c=a%b;a=b;b=c;}return Math.abs(a);}
 const norms=new Map,models=[],stats={H,representations:0,compatiblePairs:0,distinctZ:0,divisors:0,integerM:0,allMarks:0,collapsed:0};
 for(let h=1;h<=H;h++)for(let k=1;k<=H;k++){const R=h*h+h*k+k*k,mr=(2*h+k)%3,key=3*R+mr;
  let g=norms.get(key);if(!g){g=[];norms.set(key,g);}g.push([h,k]);stats.representations++;}
 function divisors(G){let d=[];for(let i=1;i*i<=G;i++)if(G%i===0){d.push(i);if(i*i!==G)d.push(G/i);}return d;}
 for(const [key,rep] of norms){if(rep.length<2)continue;const R=Math.floor(key/3),mr=key%3;
  const rows=rep.map(([h,k])=>[(-2*h-k+mr)/3,(h-k+mr)/3,(h+2*k+mr)/3]);
  for(let i=0;i<rows.length;i++)for(let j=i+1;j<rows.length;j++){stats.compatiblePairs++;const z=[...rows[i],...rows[j]];
   if(new Set(z).size<6)continue;stats.distinctZ++;let G=0;for(let b=1;b<5;b++)for(let d=b+1;d<6;d++){G=gcd(G,(z[0]-z[b])*(z[0]-z[d])*(z[b]-z[d]));}
   for(let c of divisors(G)){if(c<2)continue;stats.divisors++;const M2=R+3*(c-1),m=Math.round(Math.sqrt(M2));
    if(m*m!==M2||m%3!==mr)continue;stats.integerM++;const u=(m-mr)/3,t=z.map(v=>v+u),x=t.map(v=>(v*v-1)/c);
    if(x.some(v=>!Number.isInteger(v)||v<=0))continue;stats.allMarks++;if(new Set(x).size<6){stats.collapsed++;continue;}
    const n=t.map((v,k)=>(1+x[k])*v-m*x[k]);if(n[0]!==n[1]||n[1]!==n[2]||n[3]!==n[4]||n[4]!==n[5]||n[0]===n[3])throw Error('line');
    let gap=0;for(let s of x)gap=gcd(gap,s-x[0]);models.push({c,m,n:[n[0],n[3]],x,t,gap});
    if(models.length>=cap)throw Error('model cap reached');
   }
  }
 }
 return {stats,models};
}
module.exports={nodalControls};
if(require.main===module)console.log(JSON.stringify(nodalControls(700)));
