function arithmetic(mask,T){
 const w=[1,2,3,4,5,6,7,8,9];let D=[1];for(let i=1;i<9;i++){const s=mask>>(i-1)&1?-1:1,z=Array(D.length+w[i]).fill(0);for(let h=0;h<D.length;h++){z[h]+=D[h];z[h+w[i]]-=s*D[h];}D=z;}const P=new Uint8Array(2*T+1);P[0]=1;for(let a of w)for(let n=a;n<P.length;n++)P[n]^=P[n-a];if(P.some((v,i)=>i>=T&&v!==P[i-T]))throw Error('parity period');
 const par=Array.from(P.slice(0,T)),d=D.length-1,coef=[];for(let n=0;n<T;n++){let m=0,base=0,mp=new Map;for(let j=1;j<=d;j++)if(par[(T+n-j)%T]){let c=D[j];base-=c;if(c){let z=mp.get(c)||[0,0];if(m<32)z[0]|=1<<m;else z[1]|=1<<(m-32);mp.set(c,z);}m++;}let remain=m+par[n]-par[(T+n-d)%T];coef.push({m,base,groups:[...mp],mod:2**remain,active:par[n]});}return{P:par,coef,d,T,D};}
function noTernary(v,t,last,limit=250000){
 const pc=x=>{x-=(x>>>1)&0x55555555;x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0F0F0F0F)*0x01010101)>>>24;};
 let size=2**v.coef[(t+1)%v.T].m;if(size>limit)return null;let fr=Array.from({length:size},(_,i)=>i),mx=size;
 for(let n=t+1;n<=last;n++){const {base,groups,mod,active}=v.coef[n%v.T],next=new Set;for(let g of fr){let lo=g>>>0,hi=Math.floor(g/4294967296),y=base;for(let[c,b]of groups)y+=2*c*(pc(lo&b[0])+pc(hi&b[1]));for(let sign of[-1,1]){let z=sign-y;if(Math.abs(z)>1||(Math.abs(z)&1)!==active)continue;next.add((active?2*g+Number(z>0):g)%mod);}}if(!next.size)return{lo:t-v.d+1,mid:t,hi:n,count:size,peak:mx};if(next.size>limit)return null;mx=Math.max(mx,next.size);fr=[...next];}
 return null;}

const windows=[[1247,1290,1383],[1796,1839,1935],[1936,1979,2067],[2434,2477,2557],[2752,2795,2871],[3245,3288,3388],[4051,4094,4175],[4363,4406,4506],[4695,4738,4826],[4836,4879,4979],[5283,5326,5410],[5939,5982,6050],[6742,6785,6877],[7152,7195,7261],[8000,8043,8109],[8409,8452,8549],[8732,8775,8867],[9518,9561,9644],[9970,10013,10071]];
function verify(){const v=arithmetic(212,10080);let end=-1;for(let [l,m,r]of windows){if(l<=end||l!==m-v.d+1||r>=v.T)throw Error("overlap or range");const z=noTernary(v,m,r,250000);if(!z||z.lo!==l||z.hi!==r)throw Error("unchecked window");end=r;}return{period:v.T,disjoint_windows:windows.length,intervals:windows};}
if(require.main===module)console.log(JSON.stringify(verify(),null,2));
module.exports={verify};
