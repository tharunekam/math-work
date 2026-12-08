function replay(){
  const pc=x=>{let c=0;while(x){x&=x-1;c++}return c};
  const choose=(n,k)=>{if(k<0||k>n)return 0;let a=1;for(let i=1;i<=k;i++)a=a*(n-i+1)/i;return a};
  const anchors=new Map();
  function sets(n,k){let key=n+":"+k;if(anchors.has(key))return anchors.get(key);let out=[];function go(start,vs,mask){if(vs.length===k){out.push({vs:[...vs],mask});return}for(let i=start;i<=n-(k-vs.length);i++){vs.push(i);go(i+1,vs,mask|(1<<i));vs.pop()}}go(0,[],0);anchors.set(key,out);return out}
  const stats={graphs:0,groups:0,anchor_sets:0,projection_inequalities:0,support_inequalities:0,averaged_caps:0,exact_conference_moments:0,conference_triangle_caps:0,failures:0};
  function ok(x,ctx){if(!x){stats.failures++;throw Error(JSON.stringify(ctx))}}
  function analyze(n,red,extra){
    stats.graphs++;
    const all=(1<<n)-1,blue=red.map((r,v)=>all&~(r|(1<<v)));
    let B2=0,B3=0;
    for(let u=0;u<n;u++)for(let v=u+1;v<n;v++){let c=(red[u]&(1<<v))?red:blue;B2=Math.max(B2,pc(c[u]&c[v]));for(let w=v+1;w<n;w++)if((c[u]&(1<<w))&&(c[v]&(1<<w)))B3=Math.max(B3,pc(c[u]&c[v]&c[w]))}
    let Gs=[all];if(extra){let g=0;for(let v=0;v<n;v++)if(Math.abs(2*pc(red[v])-(n-1))<=1)g|=1<<v;if(g!==all)Gs.push(g)}
    let sat=n===4*B2+5;
    for(let G of Gs){stats.groups++;const g=pc(G);for(let k=1;k<=Math.min(4,n-2);k++){
      const L=1<<k,as=sets(n,k);let sumV=0;
      for(let S of as){stats.anchor_sets++;const counts=new Array(L).fill(0);let m=0;for(let v=0;v<n;v++)if((G&(1<<v))&&!(S.mask&(1<<v))){let a=0;for(let i=0;i<k;i++)if(red[v]&(1<<S.vs[i]))a|=1<<i;counts[a]++;m++}
        const V=L*counts.reduce((a,x)=>a+x*x,0)-m*m;sumV+=V;
        const Z=counts.filter(x=>x===0).length;ok(Z*(V+m*m)<=L*V,{n,k,m,V,Z});stats.support_inequalities++;
        for(let P=1;P<L;P++){const scale=1<<pc(P),cell=new Array(L).fill(0);for(let a=0;a<L;a++)cell[a&P]+=counts[a];for(let b=P;;b=(b-1)&P){let x=scale*cell[b]-m;ok(x*x<=(scale-1)*V,{n,k,m,V,P,b,x});stats.projection_inequalities++;if(b===0)break}}
      }
      if(k>=2){const lhs=Math.max(0,g-k-4*B2);ok(as.length*lhs*lhs<=3*sumV,{n,k,g,B2,sumV});stats.averaged_caps++}
      if(sat&&G===all){let m=n-k,D=choose(n-2,k),H=choose((n-3)/2,k);let num=(L-1)*m*D+m*(m-1)*(L*H-D);ok(sumV*D===as.length*num,{n,k,sumV,D,num});stats.exact_conference_moments++}
    }}
    if(sat&&n>=8){let k=6,L=1<<k,m=n-k,D=choose(n-2,k),H=choose((n-3)/2,k),num=(L-1)*m*D+m*(m-1)*(L*H-D),lhs=Math.max(0,m-8*B3);ok(lhs*lhs*D<=7*num,{n,k,B3,num,D});stats.conference_triangle_caps++}
  }
  for(let n=3;n<=6;n++){let edges=[];for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)edges.push([u,v]);for(let j=0;j<(1<<edges.length);j++){let red=new Array(n).fill(0);for(let i=0;i<edges.length;i++)if(j&(1<<i)){let [u,v]=edges[i];red[u]|=1<<v;red[v]|=1<<u}analyze(n,red,n<=5||j%64===0)}}
  for(let n of [5,13,17,29]){let qr=new Set();for(let i=1;i<n;i++)qr.add(i*i%n);let red=Array.from({length:n},(_,u)=>{let r=0;for(let v=0;v<n;v++)if(qr.has((v-u+n)%n))r|=1<<v;return r});analyze(n,red,true)}
  return stats;
}
console.log(JSON.stringify(replay(), null, 2));
