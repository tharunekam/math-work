'use strict';
/* A maximum matching from labels to pair variables gives the largest possible number of distinct labels in a subset. If it exceeds the required minimum, every fixed choice on any one pair is still supported. */
function exactPaletteSupport(n,K=9,shapes=[[10,8],[8,7]]){
 const idx=Array.from({length:n},()=>[]);let count=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)idx[i][j]=idx[j][i]=count++;
 const subsets=[];for(const [k,min]of shapes){function rec(P,i){if(P.length===k){const E=[];for(let a=0;a<k;a++)for(let b=a+1;b<k;b++)E.push(idx[P[a]][P[b]]);subsets.push({E,min,witness:[]});return;}for(let j=i;j<=n-k+P.length;j++)rec([...P,j],j+1);}rec([],0);}
 return dom=>{let changed=false;for(const sub of subsets){const {E,min,witness}=sub;
 if(witness.length>=min&&witness.every(([e,b])=>dom[e]&b)&&(witness.length>min||witness.every(([e,b])=>dom[e]===b)))continue;
 let used=0;const fixed=[];for(const e of E){const m=dom[e];if(!(m&(m-1))&&!(used&m)){used|=m;fixed.push([e,m]);if(fixed.length>=min)break;}}
 if(fixed.length>=min){sub.witness=fixed;continue;}const possible=Array.from({length:K},()=>[]);for(const e of E)for(let m=dom[e];m;m&=m-1)possible[31-Math.clz32(m&-m)].push(e);
 function match(skip,bit,need){const at=new Int8Array(count),seen=new Uint8Array(count);at.fill(-1);let size=0;function aug(c){for(const e of possible[c])if(e!==skip&&!seen[e]){seen[e]=1;if(at[e]<0||aug(at[e])){at[e]=c;return true;}}return false;}
 for(let c=0;c<K;c++)if((1<<c)!==bit){seen.fill(0);if(aug(c)&&++size>=need)break;}return {size,at};}
 const M=match(-1,0,min+1);if(M.size<min)return {ok:false,rule:'subset-palette-matching'};const W=[];for(const e of E)if(M.at[e]>=0)W.push([e,1<<M.at[e]]);sub.witness=W;
 if(M.size>min)continue;for(const [e,b]of W){let keep=b;for(let v=dom[e]&~b;v;v&=v-1){const t=v&-v;if(1+match(e,t,min-1).size>=min)keep|=t;}const m=dom[e]&keep;if(!m)return {ok:false,rule:'subset-palette-matching-domain'};if(m!==dom[e]){dom[e]=m;changed=true;}}}
 return {ok:true,changed};};}
module.exports={exactPaletteSupport};
