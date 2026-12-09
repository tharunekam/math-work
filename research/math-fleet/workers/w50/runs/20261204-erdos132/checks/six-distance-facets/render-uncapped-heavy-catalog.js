'use strict';
const fs=require('node:fs'),path=require('node:path');
function render(bank,selected,forests,out){
 const schedule=['UncappedHeavyCatalog'],zeros=(i,n=2)=>String(i).padStart(n,'0');
 function emit(name,imports,namespace,body){const lines=['module','prelude',...imports.map(k=>'public import '+k),'public import Init.Tactics','@[expose] public section','noncomputable section','set_option maxHeartbeats 0','set_option maxRecDepth 50000','namespace Erdos132.UncappedHeavyCover.'+namespace,'open Erdos132.UncappedHeavyCover',...body,'end Erdos132.UncappedHeavyCover.'+namespace,'end',''];fs.writeFileSync(path.join(out,name+'.lean'),lines.join('\n'));schedule.push(name);}
 for(let r=0;r<36;r++){
  const entries=selected[r].patterns,allowed=selected[r].fresh,cases=forests[r].all,ns='R'+r,stem='UncappedHeavyR'+zeros(r),table=stem+'Book',parts=[],keys=[];
  const rows=entries.map(([m,t])=>{let p=0;for(let i=0;i<7;i++)if((m>>i)&1){p+=t%5*5**i;t=Math.floor(t/5);}if(t)throw Error('long cylinder');return [m,p];});
  const defs=[];
  function book(lo,hi){if(lo>=hi)return '.empty';const i=Math.floor((lo+hi)/2),L=book(lo,i),R=book(i+1,hi),expr='(.node '+i+' ⟨'+rows[i].join(',')+'⟩ '+L+' '+R+')';if(hi-lo>=8){const name='book'+i;defs.push('def '+name+' : Book := '+expr);return name;}return expr;}
  const root=book(0,rows.length);
  const key=({h,mask})=>128*h+mask;
  function tree(nodes,id){const a=nodes[id];if(a[0]===-2)return '(.rule '+a[1]+')';if(a[0]===-3)return '(.except '+a[1]+')';return '(.split '+a[0]+' '+a.slice(1).map(x=>tree(nodes,x)).join(' ')+')';}
  emit(table,['UncappedHeavyCatalog'],ns,[...defs,'def bank : Book := '+root,'def allowed : List Nat := ['+allowed.join(',')+']','def base : List Nat := ['+[...bank.seven[r].word].join(',')+']']);
  let groups=[],bucket=[],mass=0;
  for(const v of cases){if(bucket.length&&(mass+v.nodes.length>95||bucket.length===12)){groups.push(bucket);bucket=[];mass=0;}bucket.push(v);mass+=v.nodes.length;}
  if(bucket.length)groups.push(bucket);
  groups.forEach((vs,j)=>{
   const body=[],m=stem+'Group'+zeros(j,3);parts.push(m);keys.push('ks'+j);
   for(const v of vs)body.push('def tree'+key(v)+' : Tree := '+tree(v.nodes,0),'theorem hit'+key(v)+' : GoodKey bank allowed '+key(v)+' := ⟨tree'+key(v)+',by decide⟩');
   body.push('def ks'+j+' : List Nat := ['+vs.map(key).join(',')+']','theorem pass'+j+' : GoodKeys bank allowed ks'+j+' := '+vs.reduceRight((acc,v)=>'⟨hit'+key(v)+','+acc+'⟩','True.intro'));
   emit(m,[table],ns,body);
  });
  const balanced=(a,fn,empty)=>a.length===0?empty:a.length===1?a[0]:fn(balanced(a.slice(0,a.length>>1),fn,empty),balanced(a.slice(a.length>>1),fn,empty));
  const stack=stem+'Keys',kl=balanced(keys,(a,b)=>'('+a+'++'+b+')','[]'),gf=balanced(groups.map((v,i)=>'pass'+i),(a,b)=>'(GoodKeys.append '+a+' '+b+')','True.intro');
  emit(stack,parts.length?parts:[table],ns,['def keys : List Nat := '+kl,'theorem completeKeys : GoodKeys bank allowed keys := '+gf]);
  const covnames=[];for(let h=0;h<5;h++){const name=stem+'Hue'+h;covnames.push(name);emit(name,[stack],ns,['theorem hue'+h+' : coverHue base keys '+h+'=true := by decide']);}
  const term='theorem register (h : Nat) (hh : h<5) (f : Nat→Fin 5) (high : 14≤base.count h+population f h)\n    (excluded : ∀ id r, bank.lookup id=some r → ¬r.matches f) : ∃ raw∈allowed, Exact f raw := by\n  apply certified_heavy bank allowed base keys h hh _ completeKeys f high excluded\n  have casesH : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 := by omega\n  rcases casesH with rfl|rfl|rfl|rfl|rfl\n'+[0,1,2,3,4].map(h=>'  · exact hue'+h).join('\n');
  emit(stem+'Complete',covnames,ns,[term,'#print axioms register']);
 }
 fs.writeFileSync(path.join(out,'UncappedHeavySchedule.txt'),schedule.join('\n')+'\n');return schedule.length;
}
module.exports=render;
if(require.main===module){const [bank,patterns,trees,out]=process.argv.slice(2);console.log(render(...[bank,patterns,trees].map(f=>JSON.parse(fs.readFileSync(f,'utf8'))),out));}
