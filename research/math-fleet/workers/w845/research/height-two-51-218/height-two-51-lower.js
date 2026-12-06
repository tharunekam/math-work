function arithmetic(mask,T){
 const w=[1,2,3,4,5,6,7,8,9];let D=[1];for(let i=1;i<9;i++){const s=mask>>(i-1)&1?-1:1,z=Array(D.length+w[i]).fill(0);for(let h=0;h<D.length;h++){z[h]+=D[h];z[h+w[i]]-=s*D[h];}D=z;}const P=new Uint8Array(2*T+1);P[0]=1;for(let a of w)for(let n=a;n<P.length;n++)P[n]^=P[n-a];if(P.some((v,i)=>i>=T&&v!==P[i-T]))throw Error('parity period');
 const par=Array.from(P.slice(0,T)),d=D.length-1,coef=[];for(let n=0;n<T;n++){let m=0,base=0,mp=new Map;for(let j=1;j<=d;j++)if(par[(T+n-j)%T]){let c=D[j];base-=c;if(c){let z=mp.get(c)||[0,0];if(m<32)z[0]|=1<<m;else z[1]|=1<<(m-32);mp.set(c,z);}m++;}let remain=m+par[n]-par[(T+n-d)%T];coef.push({m,base,groups:[...mp],mod:2**remain,active:par[n]});}return{P:par,coef,d,T,D};}
function noTernary(v,t,last,limit=250000){
 const pc=x=>{x-=(x>>>1)&0x55555555;x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0F0F0F0F)*0x01010101)>>>24;};
 let size=2**v.coef[(t+1)%v.T].m;if(size>limit)return null;let fr=Array.from({length:size},(_,i)=>i),mx=size;
 for(let n=t+1;n<=last;n++){const {base,groups,mod,active}=v.coef[n%v.T],next=new Set;for(let g of fr){let lo=g>>>0,hi=Math.floor(g/4294967296),y=base;for(let[c,b]of groups)y+=2*c*(pc(lo&b[0])+pc(hi&b[1]));for(let sign of[-1,1]){let z=sign-y;if(Math.abs(z)>1||(Math.abs(z)&1)!==active)continue;next.add((active?2*g+Number(z>0):g)%mod);}}if(!next.size)return{lo:t-v.d+1,mid:t,hi:n,count:size,peak:mx};if(next.size>limit)return null;mx=Math.max(mx,next.size);fr=[...next];}
 return null;}


const certificates=[[21,189,0,64],[330,464,1,9614],[504,732,0,547],[877,1068,0,920],[1118,1280,1,8798],[1305,1521,1,8557],[1583,1763,0,1626],[1796,1935,0,1839],[1936,2067,0,1979],[2073,2222,1,7856],[2227,2431,1,7647],[2435,2557,0,2478],[2579,2751,0,2622],[2752,2871,0,2795],[2875,3035,0,2918],[3048,3232,0,3091],[3248,3388,0,3291],[3416,3586,1,6492],[3647,3842,1,6236],[3858,4014,1,6064],[4052,4175,0,4095],[4237,4391,0,4280],[4394,4582,1,5496],[4625,4748,1,5330],[4814,4973,0,4857],[5027,5194,1,4884],[5209,5336,1,4742],[5338,5497,1,4581],[5528,5669,0,5571],[5752,5904,1,4174],[5941,6050,0,5984],[6057,6242,1,3836],[6417,6600,0,6460],[6605,6785,0,6648],[6803,6987,1,3091],[7000,7160,1,2918],[7164,7283,1,2795],[7284,7456,1,2622],[7478,7600,1,2478],[7604,7808,0,7647],[7812,7945,0,7855],[7956,8074,1,2004],[8098,8237,1,1841],[8272,8452,1,1626],[8478,8644,0,8521],[8652,8787,1,1291],[8809,9014,0,8852],[9093,9312,1,766],[9392,9594,1,484],[9714,9876,1,202],[9972,10071,0,10015]];
function verify() {
 const v=arithmetic(212,10080),t=v.T,axis=t-45;let end=-1;
 if(v.D.some((c,i)=>c!==v.D[v.d-i])&&v.D.some((c,i)=>c!==-v.D[v.d-i]))throw Error("denominator reciprocity");
 for(let i=0;i<t;i++)if(v.P[i]!==v.P[((axis-i)%t+t)%t])throw Error("parity reflection");
 for(let [a,b,reflect,mid] of certificates) {
   if(a<=end||b>=t||a>b)throw Error("non-disjoint windows");
   const l=reflect?axis-b:a,r=reflect?axis-a:b;
   const test=noTernary(v,mid,r,262144);
   if(!test||test.lo!==l||test.hi!==r)throw Error("unchecked certificate");
   end=b;
 }
 return {period:t,number:certificates.length,disjoint:certificates.map(a=>a.slice(0,2))};
}
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(verify(),null,2));
