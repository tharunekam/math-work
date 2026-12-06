function residualAudit(){
 let fullFans=0,fullExtensions=0,fullWithEndpoint=0,partialExtensions=0,rankPreservingPartial=0,actualDoublePairs=0,ambientResiduals=0;
 const edge=(g,x,y)=>{g[x]|=1<<y;g[y]|=1<<x;};
 function alpha(g){let best=0;const go=(i,m,k)=>{if(k+g.length-i<=best)return;if(i===g.length){best=k;return;}if(!(g[i]&m))go(i+1,m|(1<<i),k+1);go(i+1,m,k);};go(0,0,0);return best;}
 const check=(x,m)=>{if(!x)throw Error(m);};
 function isIndependent(g,m){return g.every((v,i)=>!(m>>i&1)||!(v&m));}
 for(let r=0;r<=3;r++){
   const pairs=[];for(let i=0;i<r;i++)for(let j=i+1;j<r;j++)pairs.push([i,j]);
   for(let pattern=0;pattern<3**pairs.length;pattern++){
     const F=Array(3*r+2).fill(0),t=i=>2+3*i,x=i=>3+3*i,y=i=>4+3*i;
     edge(F,0,1);for(let i=0;i<r;i++){edge(F,0,x(i));edge(F,1,y(i));edge(F,t(i),x(i));edge(F,t(i),y(i));}
     let p=pattern;
     for(const [i,j] of pairs){const d=p%3+1;p=Math.floor(p/3);if(d&1)edge(F,x(i),y(j));if(d&2)edge(F,x(j),y(i));}
     fullFans++;
     for(let m=0;m<1<<F.length;m++)if(isIndependent(F,m)){
       const G=F.map((v,i)=>v|((m>>i&1)<<F.length)).concat(m);
       check(alpha(G)===r+2,"full fan rank increase");fullExtensions++;if(m&3)fullWithEndpoint++;
     }
     // Add an unused witness vertex s and a further vertex z.
     const s=F.length,P=F.concat(0);
     for(let m=0;m<1<<P.length;m++)if(isIndependent(P,m)){
       const G=P.map((v,i)=>v|((m>>i&1)<<P.length)).concat(m);
       partialExtensions++;
       if(alpha(G)!==r+2)continue;
       rankPreservingPartial++;
       check(m>>s&1,"unused witness dominates extra vertex");
       let T=1<<s;for(let i=0;i<r;i++)T|=1<<t(i);
       check(isIndependent(G,T)&&!(T&(G[0]|G[1])),"actual critical witness");
       let slots=[];
       for(let i=0;i<G.length;i++)if(T>>i&1){
         let N=[];for(let j=2;j<G.length;j++)if(!(T>>j&1)&&(G[j]&T)===(1<<i))N.push(j);
         if(N.length===2)slots.push([i,N[0],N[1]]);
         else check(N.length<=1,"slot size");
       }
       check(slots.length===r,"actual double slots");
       let D=0,fan=3;for(const [i,j,k] of slots){D|=1<<i;fan|=1<<i|1<<j|1<<k;}
       const S=T&~D;let closed=S;for(let i=0;i<G.length;i++)if(S>>i&1)closed|=G[i];
       check((((1<<G.length)-1)&~closed)===fan,"exact residual");ambientResiduals++;
       for(let i=0;i<slots.length;i++)for(let j=i+1;j<slots.length;j++){const [,a,b]=slots[i],[,c,d]=slots[j];check((G[a]>>c&1)||(G[a]>>d&1)||(G[b]>>c&1)||(G[b]>>d&1),"actual cross edge");actualDoublePairs++;}
     }
   }
 }
 return {fullFans,fullExtensions,fullWithEndpoint,partialExtensions,rankPreservingPartial,actualDoublePairs,ambientResiduals,passed:true};
}
console.log(JSON.stringify(residualAudit(), null, 2));
