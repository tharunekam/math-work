function abs(x){return x<0n?-x:x}
function gcd(a,b){a=abs(a);b=abs(b);while(b){let r=a%b;a=b;b=r}return a}
function frac(a,b=1n){if(!b)throw Error('zero denominator');if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]}
function plus(a,b){let g=gcd(a[1],b[1]),d=b[1]/g,q=a[1]/g;return frac(a[0]*d+b[0]*q,a[1]*d)}
function neg(a){return [-a[0],a[1]]}
function minus(a,b){return plus(a,neg(b))}
function mult(a,b){let u=gcd(a[0],b[1]),v=gcd(b[0],a[1]);return [a[0]/u*(b[0]/v),a[1]/v*(b[1]/u)]}
function div(a,b){return mult(a,frac(b[1],b[0]))}
function eq(a,b){return a[0]===b[0]&&a[1]===b[1]}
function int(a){return [BigInt(a),1n]}
function key(a){return a[0]+'/'+a[1]}
function isqrt(n){if(n<0n)throw Error('negative');if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){let v=(x+n/x)/2n;if(v>=x)return x;x=v;}}
function makeCurve(marks){
  const xs=marks.map(BigInt),x=xs[0],d=xs.slice(1).reduce((p,j)=>p*(x-j),1n),e=xs.slice(1).map(j=>-d*x*j/(x-j));
  const B=int(-e.reduce((s,a)=>s+a,0n)),C=int(e[0]*e[1]+e[0]*e[2]+e[1]*e[2]);
  function add(p,q){if(!p)return q;if(!q)return p;let m;if(eq(p[0],q[0])){if(!eq(p[1],q[1])||p[1][0]===0n)return null;m=div(plus(mult(plus(mult(int(3),p[0]),mult(int(2),B)),p[0]),C),mult(int(2),p[1]));}
     else m=div(minus(p[1],q[1]),minus(p[0],q[0]));
     let X=minus(minus(minus(mult(m,m),B),p[0]),q[0]);let Y=minus(mult(m,minus(p[0],X)),p[1]);return [X,Y];}
  function valid(p){return p===null||eq(mult(p[1],p[1]),e.reduce((z,a)=>mult(z,minus(p[0],int(a))),int(1)))}
  const tors=[null,...e.map(r=>[int(r),int(0)])];
  function lift(s){let w=xs.reduce((z,a)=>z*(1n+a*s),1n),y=isqrt(w);if(y*y!==w)return null;let z=x*s+1n;
      let p=[frac(d*x,z),frac(x**3n*d*y,z*z)];if(!valid(p))throw Error('map');return p;}
  function project(p){if(p===null)return frac(-1n,x);if(!p[0][0])return null;return minus(div(int(d),p[0]),frac(1n,x));}
  return {xs,d,e,add,valid,tors,lift,project};
}
function survey(marks,ss,radius,cap=100000){
 const all=new Set(); const curve=makeCurve(marks),seeds=ss.map(z=>curve.lift(BigInt(z)));
 if(seeds.some(p=>p===null))throw Error('invalid seed');
 const negp=p=>p?[p[0],neg(p[1])]:null,seen=new Set(),hits=new Map();let vectors=0,clipped=0,terms=0,maxBits=0;
 function test(p,vec){if(seen.has(p?key(p[0]):'O'))return;seen.add(p?key(p[0]):'O');
   for(let j=0;j<4;j++){let q=curve.add(p,curve.tors[j]);let s=curve.project(q);if(!s)continue;let bits=Math.max(abs(s[0]).toString(2).length,s[1].toString(2).length);maxBits=Math.max(maxBits,bits);terms++;if(bits>cap){clipped++;continue}
     all.add(key(s)); if(s[1]!==1n||s[0]<=0n)continue;
     let zz=curve.xs.reduce((z,a)=>z*(1n+a*s[0]),1n);let y=isqrt(zz);if(y*y!==zz||!curve.valid(q))throw Error('positive replay');
     if(!hits.has(s[0].toString()))hits.set(s[0].toString(),{s:String(s[0]),y:String(y),coeff:vec.slice(),T:j});
   }
 }
 function walk(i,remaining,p,vec){if(i===seeds.length){vectors++;test(p,vec);return;}
   walk(i+1,remaining,p,[...vec,0]);let pp=p,qq=p;
   for(let m=1;m<=remaining;m++){pp=curve.add(pp,seeds[i]);qq=curve.add(qq,negp(seeds[i]));walk(i+1,remaining-m,pp,[...vec,m]);walk(i+1,remaining-m,qq,[...vec,-m]);}
 }
 walk(0,radius,null,[]);
 return {points:[...all],marks,seed_s:ss,radius,cap,vectors,distinct_base_x:seen.size,tested:terms,clipped,maxBits,integral_slopes:Array.from(hits.values()).sort((a,b)=>BigInt(a.s)<BigInt(b.s)?-1:1)};
}function quarticNormalize(m,slopeStrings,limit=100000){
  function less(a,b){return a[0]*b[1]<b[0]*a[1]}
  function gt(a,b){return less(b,a)}
  function rgcd(a,b){return [gcd(a[0],b[0]), a[1]/gcd(a[1],b[1])*b[1]]}
  function rlcm(a,b){return [a[0]/gcd(a[0],b[0])*b[0],gcd(a[1],b[1])]}
  function outsign(sign){
    const raw=m.map(j=>frac(BigInt(-sign),BigInt(j))).sort((a,b)=>less(a,b)?-1:1),lo=raw[0],hi=raw.at(-1),spread=minus(hi,lo);
    const points=slopeStrings.map(s=>s.split('/').map(BigInt)).map(a=>sign===1?a:neg(a)).filter(a=>gt(a,hi));
    const vals=points.map(a=>minus(a,lo)),adj=vals.map(()=>new Set()),ratios=new Set(),found=new Map(),cap=[],nt=vals.length;
    let edges=0,triangles=0,pass=0,rebases=0,maxCap=0n;
    for(let j=0;j<nt;j++)for(let i=0;i<j;i++){
      let g=rgcd(vals[i],vals[j]);
      if(gt(g,spread)){adj[i].add(j);edges++;}
    }
    function process(g){
      let sk=key(g);if(ratios.has(sk))return;ratios.add(sk);
      let max=(g[0]*spread[1]-1n)/(g[1]*spread[0]);
      if(max>BigInt(limit)){cap.push(sk);if(max>maxCap)maxCap=max;return};
      for(let k=1n;k<=max;k++){
        let q=plus(lo,div(g,int(k)));
        let delta=raw.map(r=>minus(q,r)).reduce(rlcm);
        let xx=raw.map(r=>div(delta,minus(q,r)));
        if(xx.some(c=>c[1]!==1n||c[0]<=0n))throw Error('noninteger branch');
        let marks=xx.map(c=>c[0]);
        let sl=points.map(r=>div(minus(r,q),delta)).filter(c=>c[1]===1n&&c[0]>0n).map(c=>c[0]);
        if(sl.length<3)continue;
        rebases++;
        for(let i=0;i<sl.length;i++)for(let j=i+1;j<sl.length;j++)for(let k=j+1;k<sl.length;k++){
          let abc=[sl[i],sl[j],sl[k]].sort((u,v)=>u<v?-1:1);
          let ys=marks.map(x=>abc.reduce((w,c)=>w*(1n+x*c),1n));
          if(!ys.every(y=>isqrt(y)**2n===y))continue;
          pass++;let z=marks.map((x,j)=>[x,isqrt(ys[j])]).sort((a,b)=>a[0]<b[0]?-1:1);
          let name=abc.join(',')+':'+z.map(a=>a[0]).join(',');
          found.set(name,{abc:abc.map(String),marks:z.map(a=>String(a[0])),ys:z.map(a=>String(a[1])),q:key(q),delta:key(delta)});
        }
      }
    }
    for(let i=0;i<nt;i++)for(let j of adj[i])for(let k of adj[j])if(adj[i].has(k)){let g=rgcd(rgcd(vals[i],vals[j]),vals[k]);if(gt(g,spread)){triangles++;process(g);}}
    return {sign,pts:nt,edges,triangles,distinct_g:ratios.size,capped:cap,maxCap:String(maxCap),rebases,pass,models:[...found.values()]};
  }
  return [outsign(1),outsign(-1)];
}function fullCharts(marks,ss,limit=100000){
 function cmp(a,b){let m=a[0]*b[1]-b[0]*a[1];return m<0n?-1:m>0n?1:0}
 function rgcd(a,b){return [gcd(a[0],b[0]),a[1]/gcd(a[1],b[1])*b[1]]}
 function rlcm(a,b){return [a[0]/gcd(a[0],b[0])*b[0],gcd(a[1],b[1])]}
 const x=marks.map(int),ss1=ss.map(t=>t.split('/').map(BigInt)).filter(p=>p[0]);
 const roots=ss1.map(q=>frac(-q[1],q[0])).filter(r=>!x.some(y=>eq(r,y)));
 const metrics={poles:roots.length+1,orientations:0,cubic_charts:0,capped:0,maxCap:'0',integral_rebasings:0,models:[]};
 let models=new Map(),caps=[],min_test=0;
 for(let ip=-1;ip<roots.length;ip++){
   const pole=ip<0?null:roots[ip], rawx=pole?x.map(v=>div(int(1),minus(v,pole))):x;
   const rawr=pole?[int(0),...roots.flatMap((r,j)=>ip===j?[]:[div(int(1),minus(r,pole))])]:roots;
   for(let sign of [1,-1]){metrics.orientations++;
     const orient=a=>sign===1?a:neg(a),xm=rawx.map(orient).sort(cmp),min=xm[0];
     const rr=rawr.map(orient).filter(r=>cmp(r,min)<0).sort(cmp);
     for(let i=0;i<rr.length;i++){const l=rr[i];if(pole&&l[0]>0n)break;
       let g=xm.map(v=>minus(v,l)).reduce(rgcd),hi=plus(l,g);
       if(pole&&hi[0]<=0n)continue;
       let end=i+1;while(end<rr.length&&cmp(rr[end],hi)<0)end++;
       for(let j=i+1;j<end;j++)for(let k=j+1;k<end;k++){
         let b3=[l,rr[j],rr[k]];if(pole&&!b3.some(z=>z[0]===0n))continue;
         metrics.cubic_charts++;
         const width=minus(rr[k],l),max=(g[0]*width[1]-1n)/(width[0]*g[1]);
         if(max>BigInt(limit)){metrics.capped++;if(max>BigInt(metrics.maxCap))metrics.maxCap=String(max);continue;}
         for(let m=1n;m<=max;m++){
          const q=plus(l,div(g,int(m))),ds=b3.map(e=>minus(q,e)),step=ds.reduce(rlcm);
          const ys=xm.map(z=>div(minus(z,q),step));
          if(ys.some(y=>y[1]!==1n||y[0]<=0n))continue;
          const abc=ds.map(d=>div(step,d));if(abc.some(c=>c[1]!==1n||c[0]<=0n))throw Error('bad slopes');
          const a=abc.map(c=>c[0]).sort((u,v)=>u<v?-1:1),xx=ys.map(x=>x[0]);
          metrics.integral_rebasings++;
          const vals=xx.map(t=>a.reduce((z,c)=>z*(1n+t*c),1n));if(!vals.every(v=>isqrt(v)**2n===v))continue;
          const tag=a.join(',')+':'+xx.join(',');
          if(!models.has(tag))models.set(tag,{abc:a.map(String),marks:xx.map(String),ys:vals.map(v=>String(isqrt(v))),pole:pole?key(pole):'infty',orientation:sign,chartRoots:b3.map(key),q:key(q),step:key(step)});
         }
       }
     }
   }
 }
 metrics.models=[...models.values()];return metrics;
}function runDual(){return [[4,8,17,89],[8,17,89,4870844]].map(m=>{const six=survey(m,[0,1,55,276],6),three=survey(m,[0,1,55,276],3);const affine=quarticNormalize(m,six.points,100000);const two_sided=fullCharts(m,three.points,10000);const without=({points,...rest})=>({...rest,distinct_projected:points.length});return {marks:m,six:without(six),three:without(three),affine,two_sided};});}
process.stdout.write(JSON.stringify(runDual(),null,2)+'\n');
