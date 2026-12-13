function replay(){
const S=10n**30n,ceil=(a,b)=>(a+b-1n)/b;
function masses(r,q){let a=Array(r+1).fill(0n);a[0]=1n;for(let n=0;n<r;n++){let b=Array(r+1).fill(0n);for(let s=0;s<=n&&s<=q;s++){b[s]+=BigInt(s)*a[s];if(s<q)b[s+1]+=BigInt(q-s)*a[s]}a=b}if(a.reduce((a,b)=>a+b,0n)!==BigInt(q)**BigInt(r))throw Error("mass");return a}
function beta(e,m,up=false){let v=S;for(let j=1;j<=m;j++){let x=BigInt(e)*BigInt(j);v=up?ceil(v*x,x+1n):v*x/(x+1n)}return v}
function lower(r,q){let a=masses(r,q);a[2]-=BigInt(r)*BigInt(q)*BigInt(q-1);if(a[2]<0n)throw Error("extreme mass");let n=0n;for(let s=2;s<=Math.min(r,q);s++)n+=a[s]*beta(s-1,q);return n/(BigInt(q)**BigInt(r)-BigInt(q))}
function old(r){let q=r===3?7:r*r*(r-1)/2-Math.floor((r+1)/3),a=masses(r,q),d=BigInt(q)**BigInt(r)-BigInt(q);return [q,ceil(a[r]*beta(r,q-r,true),d)]}
function* comps(n,q,a=[]){if(q===1){yield [...a,n];return}for(let i=0;i<=n;i++)yield*comps(n-i,q-1,[...a,i])}
let regression={children:0,parents:0,competitors:0,wordMassChecks:0,strictComparisons:0};const support=a=>a.filter(x=>x>0).length;
const fact=[1n];for(let i=1;i<=9;i++)fact.push(fact[i-1]*BigInt(i));
for(let r=3;r<=8;r++)for(let q=2;q<=5;q++){let count=Array(r+1).fill(0n),ext=0n;for(const a of comps(r,q)){let s=support(a),w=fact[r]/a.reduce((z,x)=>z*fact[x],1n);count[s]+=w;if(s<2)continue;let forced=s===2&&Math.max(...a)===r-1;if(forced)ext+=w;let seen=new Set(),zero=false;regression.children++;for(let i=0;i<q;i++){let b=a.slice();b[i]++;let c=[];for(let j=0;j<q;j++)if(b[j]){let x=b.slice();x[j]--;if(support(x)>=2&&j!==i)c.push(x.join(","))}
if(!c.length)zero=true;if(!forced&&c.length!==(a[i]?s-1:s))throw Error("competitor count");for(const x of c){if(seen.has(x))throw Error("shared competitor");seen.add(x);regression.competitors++}regression.parents++}if(zero!==forced)throw Error("forced");}
if(ext!==BigInt(r)*BigInt(q)*BigInt(q-1)||count.some((x,i)=>x!==masses(r,q)[i]))throw Error("word mass");regression.wordMassChecks++}
let rows=[];for(let r of [4,5,6,7,8,10,12,14,16,20,24,32,40,50,64,100]){let [oldq,oldUpper]=old(r),best=0n,bq=0;for(let q=Math.max(2,Math.floor(r/2));q<=Math.ceil(r*(2+Math.log(r)));q++){let v=lower(r,q);if(v>best){best=v;bq=q}}if(best<=oldUpper)throw Error("strict comparison");regression.strictComparisons++;rows.push({r,q:bq,lower:String(best),oldq,oldUpper:String(oldUpper),certifiedGain:String(best-oldUpper)})}
for(const [r,q] of [[128,388],[256,887],[512,1996]])rows.push({r,q,lower:String(lower(r,q))});
return {scale:String(S),regression,rows}
}
console.log(JSON.stringify(replay(),null,2));
