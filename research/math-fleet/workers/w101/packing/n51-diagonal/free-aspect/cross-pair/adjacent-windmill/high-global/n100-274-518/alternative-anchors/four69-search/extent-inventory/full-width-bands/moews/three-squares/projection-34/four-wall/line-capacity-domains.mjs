function lineDomains(S,L,segments,opts={}) {
 const full=(1n<<BigInt(S+1))-1n,axis=new Uint16Array(S),m=L.length,v=[],cut=[],logs=[];
 for(let i=0;i+1<segments.length;i++)axis.fill(segments[i][1],segments[i][0],segments[i+1][0]);
 const interval=(a,b)=>a>b?0n:((1n<<BigInt(b-a+1))-1n)<<BigInt(a),rows=new Set();
 for(let i=0;i+1<segments.length;i++){const [a,h]=segments[i],b=segments[i+1][0];if(!h||a===b)continue;rows.add(a);rows.add(b-1);rows.add((a+b-1)>>1);}
 if(opts.allRows)for(let t=0;t<S;t++)if(axis[t])rows.add(t);
 const times=[...rows].sort((a,b)=>axis[a]-axis[b]||a-b);
 for(let i=0;i<m;i++){for(let o=0;o<2;o++){const w=L[i]+o,h=2*L[i]+1-w;let s=0n,a=0;
   for(let b=0;b<=S;b++){if(b<S&&axis[b]>=h)continue;if(b-a>=w)s|=interval(a,b-w);a=b+1;}v.push(s);cut.push(times.map(t=>interval(Math.max(0,t-w+1),t)));}
 if(!v[2*i]&&!v[2*i+1])return{feasible:false,rounds:0,origin:'geometry',domains:v};}
 const allowed0=new Uint8Array(m),canCover=new Uint8Array(2*m),P=Array(m+1),Q=Array(m+1);let pruning=0,rounds=0;
 while(rounds++<(opts.rounds||4)){let changed=false;for(let z=0;z<times.length;z++){const t=times[z],height=axis[t],bound=(1n<<BigInt(height+1))-1n;P[0]=1n;
   for(let i=0;i<m;i++){let x=P[i],out=0n;const k=L[i];allowed0[i]=Number(Boolean((v[2*i]&~cut[2*i][z])||(v[2*i+1]&~cut[2*i+1][z])));
    if(allowed0[i])out=x;for(let o=0;o<2;o++){const j=2*i+o;canCover[j]=Number(Boolean(v[j]&cut[j][z]));if(canCover[j])out|=x<<BigInt(k+1-o);}P[i+1]=out&bound;}
   Q[m]=1n<<BigInt(height);if(!(P[m]&Q[m]))return{feasible:false,rounds,origin:t,domains:v};
   for(let i=m-1;i>=0;i--){const k=L[i],next=Q[i+1];let out=allowed0[i]?next:0n;const zero=Boolean(P[i]&next);
     for(let o=0;o<2;o++){const j=2*i+o,h=BigInt(k+1-o),before=v[j];if(canCover[j])out|=next>>h;
      if(!zero)v[j]&=cut[j][z];if(!(P[i]&(next>>h)))v[j]&=~cut[j][z];if(v[j]!==before){changed=true;pruning++;}}
     Q[i]=out;if(!v[2*i]&&!v[2*i+1])return{feasible:false,rounds,origin:t,domains:v};}
  }if(!changed)break;}
 return{feasible:true,rounds,pruning,domains:v};
}
function domainSupportedProjection(S,L,small,core,domains){const g=core(S,L,small);return{run(segments,cap){const a=domains(S,L,segments,{allRows:false,rounds:3});if(!a.feasible)return{status:'exhausted',nodes:1,arcDisproved:true};return g.run(segments,cap,null,(x,cs)=>cs.every(c=>Boolean(a.domains[c]>>BigInt(x)&1n)));}};}
function auditLineDomains(reference,propagate){let seed=1297461;const rand=k=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%k;},out={referenceYes:0,referenceNo:0,provedNo:0,openNo:0};for(let j=0;j<360;j++){const S=12+rand(14),n=3+rand(4),L=[];while(L.length<n){const k=1+rand(10);if(!L.includes(k))L.push(k);}L.sort((a,b)=>a-b);const a=Array(S).fill(0);for(const k of L){const w=k+rand(2),h=2*k+1-w,x=rand(S-w+1);for(let p=x;p<x+w;p++)a[p]+=h;}if(j%2){let m=rand(S);while(!a[m])m=(m+1)%S;const t=rand(S);a[m]--;a[t]++;}
 const seg=[];for(let p=0;p<S;p++)if(!p||a[p]!==a[p-1])seg.push([p,a[p]]);seg.push([S,0]);const z=reference(S,L,seg,300000),v=propagate(S,L,seg,{allRows:true,rounds:16});if(z.status==='limit'||(z.status==='projection'&&!v.feasible))throw Error('mismatch');if(z.status==='projection')out.referenceYes++;else{out.referenceNo++;if(v.feasible)out.openNo++;else out.provedNo++;}}return out;}
export {lineDomains,domainSupportedProjection,auditLineDomains};
