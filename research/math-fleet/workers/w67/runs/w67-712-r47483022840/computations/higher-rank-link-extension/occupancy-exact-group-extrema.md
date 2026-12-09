# Exact grouped deletion-child minima and balanced repair-cost bound

This is a disjoint lower-construction refinement of occupancy-segmented-harris-repair.md at 0e46502906256182319a0e25a754dd34a4901a2c. Use its same random selection, Harris, priorities and eight-bin conditional Jensen estimator. Let k=r+g, s be parent support, u singleton coordinates, and m=s-u. For a parent b write P_j(X)=1+X+...+X^j. The exact deletion-child count is the coefficient [X^g] product_i P_{b_i}(X), since each deletion vector d of weight g with 0<=d_i<=b_i gives one distinct child b-d.

**Exact group minimum.** If m>0 and L=k-u-2(m-1), the minimum number of children among all parents of size k and group (s,u) is
N*(s,u)=[X^g](1+X)^u P_2(X)^(m-1) P_L(X).
If m=0, it is C(u,g) (necessarily k=s=u). Proof: for a>=b>=3, P_a P_b - P_{a+1} P_{b-1}=X^b+...+X^a, coefficientwise nonnegative. Multiplication by remaining polynomials preserves this order. Move units from any nonmaximum nonsingleton coordinate exceeding 2 to a largest coordinate until all but one nonsingleton coordinate equal 2. The final occupancy exists and attains the stated minimum, for every g simultaneously. In particular N* dominates the old zero/one/two-deletion count, and the old bound 1. This is exact at fixed group, not an optimum over all covers.

**Balanced distinct-deletion repair cost.** For s>=g and u<g put h=g-u, a=floor((k-u)/m), ell=(k-u) mod m, z=max(0,h-(m-ell)). Delete all u singleton coordinates and one unit in each of the h smallest nonsingleton coordinates. The child-to-parent multinomial numerator ratio after extracting the common 1/(k)_g factor is the product of those h coordinates. Among positive nonsingleton entries of fixed sum, this product is maximized by a balanced vector (entries a or a+1). To prove this, the product of the h smallest entries equals the minimum of the products over all h-subsets. Replace a minimum entry A and maximum entry B with A+1 and B-1 when B>=A+2. A subset containing neither is unchanged; containing both its product is nondecreasing; containing only A its product increases; containing only B its new product is at least the old product of the subset replacing B by A, because B-1>=A. Thus every new subset product is at least the old minimum. Iterate, using decreasing sum of squares. Hence the cheapest child ratio numerator is <= a^(h-z)(a+1)^z, capped by (k)_g. For u>=g the ratio numerator is 1; for s<g retain the old (k)_g bound. This strengthens the previous floor-average bound: the h-smallest balanced vector has sum <= floor(h*(k-u)/m), and balancing h integers at that larger total maximizes their product. No claim of exact cheapest deletion cost when repeated deletion could be cheaper.

Substitute N* and this improved repair bound in the previous singleton-Harris/segmented-Jensen estimator, keeping q,p, the groups and multinomial masses unchanged. All terms are monotone in the required direction (failure probability decreases with child count; f increasing; non-singleton repair coefficient decreases). The argument is valid for arbitrary q>=1, every k>r>2. Existing eight-bin estimate retained; exact arithmetic uses upward-rounded BigInt powers at scale 10^30. The old 21 numerical certificates are reproduced, then strengthened at the same q,p. Independently enumerate every labelled parent with k=4..10,q=1..5,g=1..k-3; enumerate all bounded deletion vectors, compare child counts and actual cheapest costs, and verify group-minimum attainment across the enumerated groups. No new Lean verdict, explicit large cover, global optimum, or literature-priority claim.

## Executable replay (Node.js)
```js
function replay(input){
const S=10n**30n,P=1000000000n,ceil=(a,b)=>(a+b-1n)/b;
function bin(n,j){if(j<0||n<j)return 0n;j=Math.min(j,n-j);let a=1n;for(let i=1;i<=j;i++)a=a*BigInt(n-i+1)/BigInt(i);return a}
function setup(r,g){
const k=r+g,f=[1n],C=Array.from({length:k+1},()=>Array(k+1).fill(0n));for(let n=0;n<=k;n++){C[n][0]=C[n][n]=1n;for(let i=1;i<n;i++)C[n][i]=C[n-1][i-1]+C[n-1][i];if(n)f.push(f[n-1]*BigInt(n))}
const fall=f[k]/f[r],T=Array.from({length:k+1},()=>Array(k+1).fill(0n));T[0][0]=1n;for(let s=1;s<=k;s++)for(let n=2*s;n<=k;n++)for(let i=2;i<=n-2*(s-1);i++)T[s][n]+=C[n][i]*T[s-1][n-i];
const two=[Array.from({length:g+1},(_,i)=>i===0?1n:0n)];for(let m=1;m<=k;m++)two.push(Array.from({length:g+1},(_,i)=>two[m-1][i]+(i>=1?two[m-1][i-1]:0n)+(i>=2?two[m-1][i-2]:0n)));
function oldN(s,u){let n=0n;for(let j=0;j<=Math.floor(g/2);j++)n+=bin(s-u,j)*bin(s-j,g-2*j);return n||1n}
function N(s,u){const m=s-u;if(m===0)return bin(u,g);const L=k-u-2*(m-1);let n=0n;for(let i=0;i<=Math.min(g,u);i++)for(let j=0;j<=g-i;j++)if(g-i-j<=L)n+=C[u][i]*two[m-1][j];return n}
function oldR(s,u){if(s<g)return fall;if(u>=g)return 1n;let h=g-u,L=Math.floor(h*(k-u)/(s-u)),a=Math.floor(L/h),b=L%h,z=BigInt(a)**BigInt(h-b)*BigInt(a+1)**BigInt(b);return z<fall?z:fall}
function R(s,u){if(s<g)return fall;if(u>=g)return 1n;let h=g-u,m=s-u,a=Math.floor((k-u)/m),ell=(k-u)%m,z=Math.max(0,h-(m-ell));let v=BigInt(a)**BigInt(h-z)*BigInt(a+1)**BigInt(z);return v<fall?v:fall}
function rows(n,q){let a=[];for(let s=1;s<=Math.min(n,q);s++)for(let u=0;u<=s;u++){let W=bin(q,s)*C[s][u]*(f[n]/f[n-u])*T[s-u][n-u];if(W)a.push({s,u,W})}if(a.reduce((t,x)=>t+x.W,0n)!==BigInt(q)**BigInt(n))throw Error("mass");return a}
return {r,g,k,f,fall,N,R,oldN,oldR,rows}
}
function pow(a,n,up){let v=S;const mul=(x,y)=>up?ceil(x*y,S):x*y/S;while(n){if(n&1n)v=mul(v,a);n>>=1n;if(n)a=mul(a,a)}return v}
function F(x,M){return S-pow(S-x,M,false)}
function segmented(v,B,M){
let a=0n,weighted=0n;const n=B<8n?B:8n;
for(let j=n-1n;j>=0n;j--){const b=B-j,h=b-a,hi=pow(ceil(b*S,B),B,true),lo=pow(a*S/B,B,false);let mean=ceil(hi-lo,h);if(mean>S)mean=S;weighted+=h*F(ceil(v*mean,S),M);a=b}
let u=ceil(weighted,B),global=F(ceil(v,B),M);return u<global?u:global
}
function* comps(n,q){if(q===1){yield [n];return}for(let i=0;i<=n;i++)for(const a of comps(n-i,q-1))yield [i,...a]}
let parents=0,children=0,groups=0,distinctN=0,distinctR=0;
for(let k=4;k<=10;k++)for(let g=1;g<=k-3;g++){
let z=setup(k-g,g),by=new Map();
for(let q=1;q<=5;q++)for(const b of comps(k,q)){
let s=b.filter(v=>v>0).length,u=b.filter(v=>v===1).length,key=s+","+u,n=0n,min=null;
for(const d of comps(g,q)){if(d.some((v,i)=>v>b[i]))continue;n++;let cost=d.reduce((a,v,i)=>a*z.f[b[i]]/z.f[b[i]-v],1n);if(min===null||cost<min)min=cost;children++}
if(n<z.N(s,u)||z.N(s,u)<z.oldN(s,u)||min>z.R(s,u)||z.R(s,u)>z.oldR(s,u))throw Error("group extremum");
if(s>=g){let h=Math.max(0,g-u),prod=b.filter(v=>v>=2).sort((a,b)=>a-b).slice(0,h).reduce((a,b)=>a*BigInt(b),1n);if(prod>z.R(s,u))throw Error("distinct product")}
let a=by.get(key);if(!a)by.set(key,{s,u,minN:n,maxR:min});else {if(n<a.minN)a.minN=n;if(min>a.maxR)a.maxR=min}
parents++
}
for(const a of by.values()){if(a.minN!==z.N(a.s,a.u))throw Error("minimum not attained");if(z.N(a.s,a.u)>z.oldN(a.s,a.u))distinctN++;if(z.R(a.s,a.u)<z.oldR(a.s,a.u))distinctR++;groups++}
}
let results=[];for(let [r,g,q,p,prior] of input){let z=setup(r,g),Q=BigInt(q),D=z.fall*Q**BigInt(r)*S,base=S*(P-BigInt(p))/P;let num=D*BigInt(p)/P,prev=num,nGroups=0,rGroups=0;
for(const x of z.rows(z.k,q)){const n=z.N(x.s,x.u),n0=z.oldN(x.s,x.u),rr=z.R(x.s,x.u),r0=z.oldR(x.s,x.u);if(n<n0||rr>r0)throw Error("monotone");if(n>n0)nGroups++;if(rr<r0)rGroups++;if(x.u<g){num+=x.W*rr*pow(base,n,true);prev+=x.W*r0*pow(base,n0,true)}}
for(const x of z.rows(r,q)){let M=bin(q-x.s,g);if(!M)continue;let B=bin(x.u+g,g),v=pow(base,z.N(x.s+g,x.u+g)-1n,true),v0=pow(base,z.oldN(x.s+g,x.u+g)-1n,true);let a=segmented(v,B,M),b=segmented(v0,B,M);if(a>b)a=b;num+=z.fall*x.W*ceil(base*a,S);prev+=z.fall*x.W*ceil(base*b,S)}
let lower=Number((D-num)*P/D),check=Number((D-prev)*P/D);if(check!==prior||lower<prior)throw Error("regression "+[r,g,check,prior]);results.push({r,g,q,p,prior,lower,nGroups,rGroups,upperNumerator:String(num),upperDenominator:String(D)})}
return {parents,children,groups,distinctN,distinctR,scale:String(S),probabilityDenominator:String(P),results}
}
const input=[[14,2,48,78511370,913563608],[14,3,136,26054148,973258059],[14,4,144,9897102,990046872],[20,2,88,45299696,950760800],[20,3,184,10505774,989198359],[20,4,192,2895703,997086212],[32,2,204,20930959,977514842],[32,3,280,3011999,996895808],[32,4,288,529396,999466336],[50,2,312,9600996,989717790],[50,3,424,888752,999082138],[50,4,432,100257,999898684],[64,2,396,6189905,993382833],[64,3,536,448245,999536652],[64,4,544,39451,999960068],[100,2,612,2770400,997048116],[100,3,824,128536,999866990],[100,4,832,7212,999992678],[128,2,780,1767874,998119709],[128,3,1048,64091,999933660],[128,4,1056,2804,999997148]];
console.log(JSON.stringify(replay(input),null,2));
```

## Executed receipt
```json
{
  "parents": 22652,
  "children": 189871,
  "groups": 344,
  "distinctN": 164,
  "distinctR": 1,
  "scale": "1000000000000000000000000000000",
  "probabilityDenominator": "1000000000",
  "results": [
    {
      "r": 14,
      "g": 2,
      "q": 48,
      "p": 78511370,
      "prior": 913563608,
      "lower": 913563626,
      "nGroups": 0,
      "rGroups": 1,
      "upperNumerator": "7149655268063066306264402926635864304473893330205273792",
      "upperDenominator": "82715817239518594109276160000000000000000000000000000000"
    },
    {
      "r": 14,
      "g": 3,
      "q": 136,
      "p": 26054148,
      "prior": 973258059,
      "lower": 973259539,
      "nGroups": 63,
      "rGroups": 3,
      "upperNumerator": "80793005844102648142774963574736674025932040470492263603994400",
      "upperDenominator": "3021376731599138550723208575713280000000000000000000000000000000"
    },
    {
      "r": 14,
      "g": 4,
      "q": 144,
      "p": 9897102,
      "prior": 990046872,
      "lower": 990048374,
      "nGroups": 71,
      "rGroups": 5,
      "upperNumerator": "1204762856329458456458568842491525717127803662585425274462439680",
      "upperDenominator": "121061920037882601227764648630026240000000000000000000000000000000"
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "p": 45299696,
      "prior": 950760800,
      "lower": 950760800,
      "nGroups": 0,
      "rGroups": 3,
      "upperNumerator": "17644379898492026242920331430750670731923203154332451187091933021378528",
      "upperDenominator": "358340106608435843156084877207685470093312000000000000000000000000000000"
    },
    {
      "r": 20,
      "g": 3,
      "q": 184,
      "p": 10505774,
      "prior": 989198359,
      "lower": 989198656,
      "nGroups": 120,
      "rGroups": 4,
      "upperNumerator": "227093165922744324409418813564253344869282429844565871640739689057950821161712",
      "upperDenominator": "21024528826985361482441057614605740056324840882176000000000000000000000000000000"
    },
    {
      "r": 20,
      "g": 4,
      "q": 192,
      "p": 2895703,
      "prior": 997086212,
      "lower": 997086373,
      "nGroups": 131,
      "rGroups": 7,
      "upperNumerator": "3443812869396642331293643156568252290091592910987395459402117119071045431075840",
      "upperDenominator": "1181967751028797104390266442014040079529656581095424000000000000000000000000000000"
    },
    {
      "r": 32,
      "g": 2,
      "q": 204,
      "p": 20930959,
      "prior": 977514842,
      "lower": 977514842,
      "nGroups": 0,
      "rGroups": 5,
      "upperNumerator": "2041992518297015674272748518556169499125292209905718518750272589975176478316106552549107551512001881809184",
      "upperDenominator": "90815131168080028163280463080543044318039389976490373964080729827487726436352000000000000000000000000000000"
    },
    {
      "r": 32,
      "g": 3,
      "q": 280,
      "p": 3011999,
      "prior": 996895808,
      "lower": 996895841,
      "nGroups": 288,
      "rGroups": 10,
      "upperNumerator": "248348648347735163158620723509187089006540310096420953818198540752761211499875768536995235982569110067246830800",
      "upperDenominator": "80005142709006375272412357720617395115750621970432000000000000000000000000000000000000000000000000000000000000000"
    },
    {
      "r": 32,
      "g": 4,
      "q": 288,
      "p": 529396,
      "prior": 999466336,
      "lower": 999466348,
      "nGroups": 305,
      "rGroups": 17,
      "upperNumerator": "3786000287512184729555526188172168828873101026363966505096580662575761638719027842104854711062714747652398787200",
      "upperDenominator": "7094519885296747893145231430457983472548382816785184796042291264877668369766358712320000000000000000000000000000000"
    },
    {
      "r": 50,
      "g": 2,
      "q": 312,
      "p": 9600996,
      "prior": 989717790,
      "lower": 989717790,
      "nGroups": 0,
      "rGroups": 8,
      "upperNumerator": "1391200339417714037491218141854421472913679135184433647253504276601479628251655040153407538227276871946707639939807640273332068915209866017358794371887404480",
      "upperDenominator": "135301689820063639648327629582711046014115705638584782543450237530885166533442612455863405926544011293748840761239895811553230848000000000000000000000000000000"
    },
    {
      "r": 50,
      "g": 3,
      "q": 424,
      "p": 888752,
      "prior": 999082138,
      "lower": 999082142,
      "nGroups": 675,
      "rGroups": 18,
      "upperNumerator": "30124330083729244233424018919092477451322543433979967051903986922157410723611122916754598900974535186942696989129336784169696157745841440949934254562793503069281088",
      "upperDenominator": "32820275249289103433825716508428099104030101012947087790781325870469398260247156927268918146397897944563801469191498043019520280212013056000000000000000000000000000000"
    },
    {
      "r": 50,
      "g": 4,
      "q": 432,
      "p": 100257,
      "prior": 999898684,
      "lower": 999898685,
      "nGroups": 701,
      "rGroups": 30,
      "upperNumerator": "457194727835618460416079668067816087346514130016747488720455717296999662612124777012080128384727367187417521109138812777394068298737402509291820767881487176153193600",
      "upperDenominator": "4512637934749605619617531978830032616349650165633760030194856742403560698343638048792523600705992723460906137272476581681757325430123134976000000000000000000000000000000"
    },
    {
      "r": 64,
      "g": 2,
      "q": 396,
      "p": 6189905,
      "prior": 993382833,
      "lower": 993382833,
      "nGroups": 0,
      "rGroups": 10,
      "upperNumerator": "507716442516481856258096903133817578603521155913169962438586394214052476878720915589283179634910320965383488710089132067382561957843270640200248404699386380238355303139662358509441208571292331055840",
      "upperDenominator": "76727172016007309262987209390379392736589153203975450365454360841424869951780620682462399218203077898203247713693953352925539793208656443924667464380795936986420729610240000000000000000000000000000000"
    },
    {
      "r": 64,
      "g": 3,
      "q": 536,
      "p": 448245,
      "prior": 999536652,
      "lower": 999536653,
      "nGroups": 1088,
      "rGroups": 27,
      "upperNumerator": "617993744288206104112772919895463822036866307061316444887047105276706957348067812936089257918023602100006796757904303488634177260675144155687357548300739577415033487387775949913775550616008967322939420468160",
      "upperDenominator": "1333762907137729533623228679127111354159430712938441548808941904673633083932409171108582520140189051804603454978682489121106817182745525164902214434291021399650378487902082307194880000000000000000000000000000000"
    },
    {
      "r": 64,
      "g": 4,
      "q": 544,
      "p": 39451,
      "prior": 999960068,
      "lower": 999960068,
      "nGroups": 1121,
      "rGroups": 45,
      "upperNumerator": "9347196648021261702920515459467245096556002763921581687075482138707086828219698436085808250519180602466170392658977916416765016799480442237514266870081031619814327736260506736309023916962392295821978278989760",
      "upperDenominator": "234083384603440348438726775574196239654816194252199036342973252072895736647565149981888200890108555630625958150866928336857155827543951250801328684899808488112956881558761402049495040000000000000000000000000000000"
    },
    {
      "r": 100,
      "g": 2,
      "q": 612,
      "p": 2770400,
      "prior": 997048116,
      "lower": 997048116,
      "nGroups": 0,
      "rGroups": 19,
      "upperNumerator": "14393387538311935054701615889840190814361778235639804772451163163373327771252293847874573254183736330361734881801505402729030865946668727737478199475313140935554393622745770835299217489366722399725641843212465979136157152106219994164616820563733842640415298587891212909754472764137653181298110100738587819459520",
      "upperDenominator": "4876000709059344616936508320111470677202357077574466363748875470565548096521605360270797643820768860569268822865928868352936060624077106883723500535577064215072809185852065481968001837578970811783765647825144129381455044936796068733181350723081434077104382736664537070303939030679552000000000000000000000000000000"
    },
    {
      "r": 100,
      "g": 3,
      "q": 824,
      "p": 128536,
      "prior": 999866990,
      "lower": 999866991,
      "nGroups": 2600,
      "rGroups": 45,
      "upperNumerator": "552536215871505628913912402990537441719685375792326368785555674039993211071035300862815746458288644153006465047303962533904199258290160038415479024466482985570768571443051143342100857512879957129724610766704743957824518321379104956208616421589925284143076222230170956883732053102817149604675685476633040075453022027440866624",
      "upperDenominator": "4154128629009848192146762058563067154045794312851749517560140952275962796800868409761961836409039626269177516222084403400654850376855569561930601444646372586817146138619643262111898657773306579736629136546341700009859797071490682019898960492725000332347715853236617173656746207613106255292956409856000000000000000000000000000000"
    },
    {
      "r": 100,
      "g": 4,
      "q": 832,
      "p": 7212,
      "prior": 999992678,
      "lower": 999992678,
      "nGroups": 2651,
      "rGroups": 74,
      "upperNumerator": "8312663736184034134954334002286090923699443212841436777473268379587835881986935633883896631381174412485544893085577693715437358328360132922762523180056260156925784063643466650594162281013363321149390030386444810114714030495885465998517225454444624513143476546964993126750996909059968322439143115169187149269588023486487485440",
      "upperDenominator": "1135336861763292486004917136284011722279079904458777643158496021903712214199521143962502803693568705675163422089203487632695763211263542013091695432660501625791946907564511847631361151043992533684063590898013126858860821995748376322633828605624576643685615430036229677585346774530478258102735181185024000000000000000000000000000000"
    },
    {
      "r": 128,
      "g": 2,
      "q": 780,
      "p": 1767874,
      "prior": 998119709,
      "lower": 998119709,
      "nGroups": 0,
      "rGroups": 27,
      "upperNumerator": "486258369551153879790543865791022556879643647309048685388653020887344897128146828475666942536769576755947828792506900956456749283853281704187087439298733993234973128160621174572561117057526222339675767237792136806038737513457298027967460176336833415377671574297322680519744746780564879950563978603729696970042326812913906760166317186815691509423419384558858166119159282573239639668487026331660707165800",
      "upperDenominator": "258608149700558983283101493366620313327078458597210388063204392666648934040743479744755188729175287329653770948739998806177829525157242489734655582652888242249758939910452674554035126351815730860573983693349633422075138314818553275566410665295872000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"
    },
    {
      "r": 128,
      "g": 3,
      "q": 1048,
      "p": 64091,
      "prior": 999933660,
      "lower": 999933660,
      "nGroups": 4224,
      "rGroups": 59,
      "upperNumerator": "58860389838778885463250466754560004734278802374791399274002095636644519768206751952816839414508191005550779910059200515926294924199949726413374314211143216708038788545460256042184440669282889954522254816714432692156406544696632416182945892661448570590599461111144751502288899456862265363513657577421639122284336276471381802207243063057761231749586333652560006311518903014501198290433561929634310737682620949824112554800",
      "upperDenominator": "887255166986737259265843166087026174428584880432812498941495344796044185834923746266815713098120477149927234937419595920108730714229552290685920697950391966173483946271070920951705458173013344807663004856629343895086065774958648821570986381466125848877631594561675837825944457136038669158566369443559572112143213002941223869885947630707967144869651892932348630902183159818322123909375952158720000000000000000000000000000000"
    },
    {
      "r": 128,
      "g": 4,
      "q": 1056,
      "p": 2804,
      "prior": 999997148,
      "lower": 999997148,
      "nGroups": 4289,
      "rGroups": 97,
      "upperNumerator": "883810064176454469240168815953323278848238723371177757387627996475121569090991653988374858505536208254580045673288425709770688195424922841851764547823835555141932371572467207512483645323186169471176820670424015474493271846955590196457951632666156148531615350389512178348802221973974183126168305656562883793659248694774848837707887029388389122396132690466019259585333269478493708310584427173283376581705164069017945417600",
      "upperDenominator": "309998661590320065613514399055537142747212863433867531566395250858315237683849415580756682429067993510130377777293308181275573854986340933513874531532231310408558481754352025763284506422409410740979058870037745061667841941323639232515744955665945990306126330255026042923055181594090830613989570322113463663111809937949405434319573662959459532262392237129357512314775147171872299085143490366013440000000000000000000000000000000"
    }
  ]
}
```
