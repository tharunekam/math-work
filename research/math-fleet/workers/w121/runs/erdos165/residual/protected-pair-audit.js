// Exhaustive induced-subgraph rank DP, independently of protected-pair formula.
function audit(){
 let fans=0,punctures=0,profileChecks=0,exactChecks=0,equalityChecks=0,rankChecks=0;
 const pop=n=>{let c=0;while(n){n&=n-1;c++}return c};
 for(let r=1;r<=4;r++){
 const pairs=[];for(let i=0;i<r;i++)for(let j=i+1;j<r;j++)pairs.push([i,j]);
 for(let code=0;code<3**pairs.length;code++){
 fans++;let z=code,A=Array.from({length:r},()=>Array(r).fill(false));
 for(const [i,j] of pairs){let c=z%3;z=Math.floor(z/3);A[i][j]=c!==1;A[j][i]=c!==0}
 let n=3*r+2,all=(1<<n)-1,adj=Array(n).fill(0);
 const edge=(a,b)=>{adj[a]|=1<<b;adj[b]|=1<<a};edge(0,1);
 for(let i=0;i<r;i++){let t=2+3*i,x=t+1,y=t+2;edge(t,x);edge(t,y);edge(0,x);edge(1,y);for(let j=0;j<r;j++)if(A[i][j])edge(x,4+3*j)}
 let R=new Uint8Array(1<<n);for(let s=1;s<=all;s++){let v=31-Math.clz32(s&-s),w=s^(1<<v);R[s]=Math.max(R[w],1+R[w&~adj[v]])}
 if(R[all]!==r+1)throw Error("core rank");
 const m=1<<r,exact=Array.from({length:m},()=>Array(r+2).fill(Infinity));
 for(let Z=0;Z<=all;Z++){punctures++;let H=0;for(let i=0;i<r;i++)if(((Z>>(2+3*i))&7)===1)H|=1<<i;if(!H)continue;
 let h=pop(H),c=pop(Z),d=r+1-R[all^Z];
 for(let g=1;g<=d;g++){exact[H][g]=Math.min(exact[H][g],c);if(c<3*g+h-1)throw Error("lower");if(c===3*g+h-1){equalityChecks++;if((Z&3)!==3)throw Error("endpoints");let P=0;for(let i=0;i<r;i++){let b=(Z>>(2+3*i))&7;if(b===7)P|=1<<i;else if(b!==0&&b!==1)throw Error("equality");}if(pop(P)!==g-1)throw Error("P");}}
 }
 const minima=exact.map(x=>x.slice());for(let i=0;i<r;i++)for(let H=0;H<m;H++)if(!(H&(1<<i)))for(let g=1;g<=r+1;g++)minima[H][g]=Math.min(minima[H][g],minima[H|(1<<i)][g]);
 for(let H=1;H<m;H++){
 let h=pop(H),bad=0;for(let i=0;i<r;i++){let good=false;for(let j=0;j<r;j++)if(j!==i&&(H&(1<<j))){if(A[i][j]&&A[j][i])good=true;for(let l=0;l<r;l++)if(l!==j&&l!==i&&(H&(1<<l))&&A[i][j]&&A[j][l]&&A[l][i])good=true;}if(!good)bad|=1<<i}
 for(let P=0;P<m;P++)if(!(P&H)){let Z=3;for(let i=0;i<r;i++)Z|=((P&(1<<i))?7:(H&(1<<i))?1:0)<<(2+3*i);let k=r-pop(P);if(R[all^Z]!==k+((bad&~P)?1:0))throw Error("residual");rankChecks++}
 for(let g=1;g<=r+1;g++){let k=r+1-g,possible=k>=h&&!(k===h&&(bad&H));let predicted=!possible?Infinity:(!(bad&H)&&pop(bad)<=g-1)?3*g+h-1:3*g+h;
 if(predicted!==minima[H][g])throw Error(`profile ${r},${code},${H},${g},${predicted},${minima[H][g]}`);profileChecks++;
 if(predicted!==exact[H][g])throw Error("exact");exactChecks++}
 }
 }
 }
 return {fans,punctures,profileChecks,exactChecks,equalityChecks,rankChecks,passed:true};
}
console.log(JSON.stringify(audit(),null,2));
