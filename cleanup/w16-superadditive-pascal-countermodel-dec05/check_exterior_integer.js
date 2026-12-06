function replay(){
  const out={graphs:0,redCliques:0,pureIdentities:0,mixedIdentities:0,balancedChecks:0,tangentChecks:0,familyTests:0,familyAccepted:0,failed:0};
  const choose=(n,k)=>{if(k<0||k>n)return 0;let a=1;for(let i=1;i<=k;i++)a=a*(n-i+1)/i;return Math.round(a)};
  const ok=(b,m)=>{if(!b){out.failed++;throw Error(m)}};
  for(let n=1;n<=6;n++){
    const lim=1<<n,all=lim-1,pop=Array.from({length:lim},(_,i)=>i.toString(2).replace(/0/g,"").length);
    const pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);
    for(let code=0;code<2**pairs.length;code++){
      out.graphs++;const R=Array(n).fill(0);
      for(let e=0;e<pairs.length;e++)if((code>>e)&1){const [i,j]=pairs[e];R[i]|=1<<j;R[j]|=1<<i}
      const red=Array(lim).fill(false),blue=Array(lim).fill(false);red[0]=blue[0]=true;let maxBlue=0;
      for(let a=1;a<lim;a++){const bit=a&-a,i=31-Math.clz32(bit),b=a^bit;red[a]=red[b]&&((R[i]&b)===b);blue[a]=blue[b]&&!(R[i]&b);if(blue[a])maxBlue=Math.max(maxBlue,pop[a])}
      for(let S=1;S<lim;S++)if(red[S]){
        out.redCliques++;const m=pop[S],O=all^S,vs=[];for(let v=0;v<n;v++)if(O>>v&1)vs.push(v);
        const h=vs.length,x=vs.map(v=>pop[R[v]&S]),X=x.reduce((a,b)=>a+b,0);
        if(h){
          for(let j=0;j<=m;j++){ok(2*j*X-h*j*(j+1)<=x.reduce((a,b)=>a+b*(b-1),0),"integer tangent");out.tangentChecks++}
          for(let t=1;t<=m;t++){
            const lhs=x.reduce((a,b)=>a+choose(b,t),0);
            let rhs=0,mix=0;
            for(let P=S;P;P=(P-1)&S)if(pop[P]===t){
              const W=vs.filter(v=>(R[v]&P)===P);rhs+=W.length;
              for(let b=0;b<n;b++)if(((S^P)>>b)&1)mix+=W.filter(v=>!(R[v]>>b&1)).length;
            }
            ok(lhs===rhs,"pure count");out.pureIdentities++;
            ok(mix===x.reduce((a,b)=>a+choose(b,t)*(m-b),0),"mixed count");out.mixedIdentities++;
            for(let L=0;L<=X;L++){const j=Math.floor(L/h),rem=L%h;ok(lhs>=h*choose(j,t)+rem*choose(j,t-1),"balanced Jensen");out.balancedChecks++}
          }
          for(let U=O;U;U=(U-1)&O)for(let k=2;k<=pop[U];k++)if(maxBlue<=k){
            let common=true,hasBlue=false;for(let T=U;T;T=(T-1)&U)if(pop[T]===k){let pin=S;for(let v=0;v<n;v++)if(T>>v&1)pin&=~R[v];if(!pin)common=false;if(blue[T])hasBlue=true}
            out.familyTests++;if(common){out.familyAccepted++;ok(!hasBlue,"common pin family")}
          }
        }
      }
    }
  }
  const profile=[[1,1],[2,1],[4,1],[5,1],[8,1],[11,2],[12,1],[16,1],[17,1],[22,2],[24,1]],pop=x=>x.toString(2).replace(/0/g,"").length;
  const table={1:1,2:3,3:6,4:9,5:14},Rcap=t=>table[6-t]-1-(5-t);
  let pure=0,mixed=0;for(let P=0;P<32;P++){let t=pop(P);if(P){ok(profile.reduce((s,[b,w])=>s+((b&P)===0?w:0),0)<=Rcap(t),"explicit pure cap");pure++}
    for(let i=0;i<5;i++)if(!(P>>i&1)){ok(profile.reduce((s,[b,w])=>s+((b&P)===0&&(b>>i&1)?w:0),0)<=5-t,"explicit mixed cap");mixed++}}
  const degrees=Array.from({length:5},(_,i)=>profile.reduce((s,[b,w])=>s+((b>>i&1)?w:0),0));
  ok(degrees.every(d=>d>=4&&d<=5),"explicit degrees");
  const family=[11,17,22,24];for(const a of family)for(const b of family)ok((a&b)!==0,"pairwise family");
  const weight=profile.reduce((s,[b,w])=>s+(family.includes(b)?w:0),0);ok(weight===6,"weight");
  const witness={profile,blueDegrees:degrees,pureCaps:pure,mixedCaps:mixed,family,weight,capacity:5};ok(2*3*45-14*3*4===102&&102>100&&405<=406,"n=19 exact witness");
  return {...out,witness,smallCase:{n:19,m:5,h:14,L:45,j:3,integerLower:102,pairUpper:100,continuousLhs:405,continuousRhs:406}};
}
console.log(JSON.stringify(replay(),null,2));
