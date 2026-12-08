const pc10=Uint8Array.from({length:1024},(_,m)=>m.toString(2).replace(/0/g,'').length);
function integerIncoming(P,L,M,table,stats={}){const V=P.map(i=>L[i]),n=15,N=Array.from({length:n},(_,i)=>i),S=N.map(i=>N.map(j=>{if(i===j)return null;let a=new Uint16Array(44);for(const [ba,ab,c,h]of table(i,j,M[i],M[j]))a[(ab*2+ba)*11+c]|=1<<h;return a;}));const outHi=(i,j)=>i===0?V[j].inc[0]:i>=11?(M[j]>>(i-11))&1:-1;let D=N.map(i=>{let allowed=0,fixed=0;for(let j=1;j<=10;j++)if(j!==i){let yes=false,no=false;const s=S[i][j];for(let ab=0;ab<2;ab++)for(let c=0;c<=10;c++){if(s[(2*ab+1)*11+c])yes=true;if(s[(2*ab)*11+c])no=true;}if(yes)allowed|=1<<(j-1);if(!no)fixed|=1<<(j-1);}let a=[];for(let m=allowed;;m=(m-1)&allowed){if(pc10[m]===V[i].inc[1]&&(m&fixed)===fixed)a.push(m);if(!m)break;}return a;});
for(let pass=0;pass<10;pass++){let change=false,ord=N.slice().sort((a,b)=>D[a].length-D[b].length);
for(let i of ord){const I5=i>=1&&i<=10,own=V[i],keep=[];
for(let m of D[i]){let hmin=0,hmax=0,cmin=0,cmax=0,omin=0,omax=0,hcover=0,yes=true;
for(const j of ord)if(i!==j){const J5=j>=1&&j<=10,ba=J5?(m>>(j-1))&1:0,ai=outHi(i,j),w=S[i][j],base=ba*11;let pl=12,pu=-1,hl=13,hu=-1,ol=2,ou=-1,costmin=40;for(const v of D[j]){let ab=I5?(v>>(i-1))&1:ai,c=pc10[v&m],z=w[(ab*2)*11+base+c];if(!z)continue;let h=31-Math.clz32(z&-z),H=31-Math.clz32(z),actualBa=J5?ba:outHi(j,i),cost=2*ab*h+(!ab&&!actualBa?Math.max(0,h-Math.floor((own.d-1)/2)):0);if(c<pl)pl=c;if(c>pu)pu=c;if(ol>ab)ol=ab;if(ou<ab)ou=ab;if(hl>h)hl=h;if(hu<H)hu=H;if(cost<costmin)costmin=cost;}if(pu<0){yes=false;break;}cmin+=pl;cmax+=pu;hmin+=hl;hmax+=hu;omin+=ol;omax+=ou;hcover+=costmin;if(cmin>4*own.inc[1]||hmin>2*own.h||omin>own.d||hcover>2*own.h){yes=false;break;}}
if(yes&&cmax>=4*own.inc[1]&&hmax>=2*own.h&&omax>=own.d)keep.push(m);}
if(!keep.length)return {empty:true};if(keep.length<D[i].length)change=true;D[i]=keep;}if(!change)break;}return {empty:false,D};}

module.exports=integerIncoming;
