function audit(){
  let graphs=0, witnessChecks=0, singletonChecks=0, doublePairChecks=0, fans=0, rankChecks=0, criticalEdgeChecks=0, edgeMinimalFans=0;
  const bits=n=>{let a=[];for(let i=0;n;i++,n>>>=1)if(n&1)a.push(i);return a;};
  const count=n=>bits(n).length;
  function rank(g){
    const memo=new Int8Array(1<<g.length).fill(-1);memo[0]=0;
    const f=m=>{if(memo[m]>=0)return memo[m];const b=m&-m,i=31-Math.clz32(b);return memo[m]=Math.max(f(m^b),1+f((m^b)&~g[i]));};
    return f((1<<g.length)-1);
  }
  function add(g,i,j){g[i]|=1<<j;g[j]|=1<<i;}
  function rem(g,i,j){g[i]&=~(1<<j);g[j]&=~(1<<i);}
  const check=(p,m)=>{if(!p)throw Error(m);};
  for(let n=0;n<=6;n++){
    const pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);
    for(let m=0;m<(1<<pairs.length);m++){
      const g=Array(n).fill(0);let ok=true;
      for(let k=0;k<pairs.length;k++)if(m>>k&1){const [i,j]=pairs[k];if(g[i]&g[j]){ok=false;break;}add(g,i,j);}
      if(!ok)continue;graphs++;
      const a=rank(g),full=(1<<n)-1;
      for(const [u,v] of pairs)if(g[u]>>v&1){
        const wmask=full&~(g[u]|g[v]);
        for(let T=wmask;;T=(T-1)&wmask){
          if(count(T)===a-1&&bits(T).every(t=>!(g[t]&T))){
            witnessChecks++;
            let slots=[];
            for(const t of bits(T)){
              const P=bits(full&~(T|(1<<u)|(1<<v))).filter(x=>(g[x]&T)===(1<<t));
              singletonChecks++;
              check(P.length<=2,"slot size");
              if(P.length===2){
                const x=P.find(x=>g[u]>>x&1),y=P.find(x=>g[v]>>x&1);
                check(x!==undefined&&y!==undefined&&x!==y,"opposite labels");
                slots.push([t,x,y]);
              }
            }
            check(bits(full&~(T|(1<<u)|(1<<v))).every(x=>g[x]&T),"domination");
            for(let i=0;i<slots.length;i++)for(let j=i+1;j<slots.length;j++){
              const [,x,y]=slots[i],[,xx,yy]=slots[j];doublePairChecks++;
              check((g[x]>>yy&1)||(g[xx]>>y&1),"semicomplete");
            }
          }
          if(!T)break;
        }
      }
    }
  }
  for(let r=0;r<=4;r++){
    const pairs=[];for(let i=0;i<r;i++)for(let j=i+1;j<r;j++)pairs.push([i,j]);
    for(let mask=0;mask<4**pairs.length;mask++){
      const g=Array(3*r+2).fill(0),t=i=>2+3*i,x=i=>3+3*i,y=i=>4+3*i;
      add(g,0,1);for(let i=0;i<r;i++){add(g,0,x(i));add(g,1,y(i));add(g,t(i),x(i));add(g,t(i),y(i));}
      let semi=true,tour=true;
      for(let k=0;k<pairs.length;k++){
        const [i,j]=pairs[k],s=mask>>(2*k)&3;
        if(s&1)add(g,x(i),y(j));if(s&2)add(g,x(j),y(i));
        if(!s)semi=false;if(s!==1&&s!==2)tour=false;
      }
      fans++;
      check(g.every((m,i)=>bits(m).every(j=>!(g[i]&g[j]))),"fan triangle");
      const a=rank(g);rankChecks++;check((a===r+1)===semi,"rank equivalence");
      if(semi){
        let allCritical=true;
        for(let i=0;i<g.length;i++)for(const j of bits(g[i]))if(i<j){
          let expected=true;
          if(i>=2&&j>=2&&(i-2)%3!==0&&(j-2)%3!==0){
            const ii=Math.floor((i-2)/3),jj=Math.floor((j-2)/3);
            expected=(i-2)%3===1?!(g[x(jj)]>>y(ii)&1):!(g[x(ii)]>>y(jj)&1);
          }
          rem(g,i,j);const increased=rank(g)>a;add(g,i,j);
          criticalEdgeChecks++;check(increased===expected,"edge criterion");allCritical&&=increased;
        }
        check(allCritical===tour,"tournament criterion");if(allCritical)edgeMinimalFans++;
      }
    }
  }
  return {graphs,witnessChecks,singletonChecks,doublePairChecks,fans,rankChecks,criticalEdgeChecks,edgeMinimalFans,passed:true};
}
console.log(JSON.stringify(audit(), null, 2));
