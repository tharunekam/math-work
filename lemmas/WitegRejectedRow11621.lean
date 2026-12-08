module
public import WitegRejectedCaps11621
@[expose] public section
set_option maxRecDepth 64000
set_option maxHeartbeats 20000000
namespace WitegRow11621
open WitegForest WitegRejectedDispatch

def st0 : State := ⟨2048,[31,223,607],⟨1,1⟩⟩
def st1 : State := ⟨4096,[31,223,607],⟨1,1⟩⟩
def st2 : State := ⟨4096,[223,607,3967],⟨3968,3967⟩⟩
def st3 : State := ⟨8192,[223,607,3967],⟨3968,3967⟩⟩
def st4 : State := ⟨8192,[223,607,7933],⟨7936,7933⟩⟩
def st5 : State := ⟨16384,[223,607,7933],⟨7936,7933⟩⟩
def st6 : State := ⟨32768,[223,607,7933],⟨7936,7933⟩⟩
def st7 : State := ⟨32768,[223,7933,19423],⟨154148864,154082659⟩⟩
def st8 : State := ⟨65536,[223,7933,19423],⟨154148864,154082659⟩⟩
def st9 : State := ⟨131072,[223,7933,19423],⟨154148864,154082659⟩⟩
def st10 : State := ⟨131072,[223,7933,19423,131071],⟨20204599902208,20195768197789⟩⟩
def st11 : State := ⟨262144,[223,7933,19423,131071],⟨20204599902208,20195768197789⟩⟩
def st12 : State := ⟨262144,[223,7933,131071,155383],⟨161636799217664,161565105796069⟩⟩
def st13 : State := ⟨524288,[223,7933,131071,155383],⟨161636799217664,161565105796069⟩⟩
def st14 : State := ⟨524288,[223,7933,131071,155383,524287],⟨84744234188230623232,84706484622503627803⟩⟩
def st15 : State := ⟨1048576,[223,7933,131071,155383,524287],⟨84744234188230623232,84706484622503627803⟩⟩
def st16 : State := ⟨1048576,[223,131071,155383,524287,1015423],⟨10847261976093519773696,10842419353943842336393⟩⟩
def st17 : State := ⟨1048576,[223,7933,131071,155383,1048573],⟨169488468376461246464,169412807679901459537⟩⟩
def st18 : State := ⟨1048576,[223,131071,155383,1015423,1048573],⟨21694523952187039547392,21684818027574508981147⟩⟩
def st19 : State := ⟨65536,[223,19423,63463],⟨1233190912,1232641849⟩⟩
def st20 : State := ⟨262144,[223,19423,63463],⟨1233190912,1232641849⟩⟩
def st21 : State := ⟨262144,[223,63463,155383],⟨9865527296,9861071329⟩⟩
def st22 : State := ⟨8192,[223,607,3967,8191],⟨32505856,32493697⟩⟩
def st23 : State := ⟨16384,[223,607,3967,8191],⟨32505856,32493697⟩⟩
def st24 : State := ⟨32768,[223,607,3967,8191],⟨32505856,32493697⟩⟩
def st25 : State := ⟨32768,[223,3967,8191,19423],⟨631393746944,631125076831⟩⟩
def st26 : State := ⟨65536,[223,3967,8191,19423],⟨631393746944,631125076831⟩⟩
def st27 : State := ⟨131072,[223,3967,8191,19423],⟨631393746944,631125076831⟩⟩
def st28 : State := ⟨262144,[223,3967,8191,19423],⟨631393746944,631125076831⟩⟩
def st29 : State := ⟨262144,[223,3967,19423,262111],⟨20204599902208,20195925407551⟩⟩
def st30 : State := ⟨262144,[223,3967,8191,155383],⟨5051149975552,5048968120951⟩⟩
def st31 : State := ⟨262144,[223,3967,155383,262111],⟨161636799217664,161566363466071⟩⟩
def st32 : State := ⟨131072,[223,8191,19423,126943],⟨20204599902208,20195843364799⟩⟩
def st33 : State := ⟨262144,[223,8191,19423,126943],⟨20204599902208,20195843364799⟩⟩
def st34 : State := ⟨262144,[223,19423,126943,262111],⟨646547196870656,646264522059679⟩⟩
def st35 : State := ⟨262144,[223,8191,126943,155383],⟨161636799217664,161565707128279⟩⟩
def st36 : State := ⟨262144,[223,126943,155383,262111],⟨5172377574965248,5170082903320759⟩⟩
def st37 : State := ⟨524288,[223,126943,155383,262111],⟨5172377574965248,5170082903320759⟩⟩
def st38 : State := ⟨524288,[223,126943,155383,524221],⟨10344755149930496,10340146081857349⟩⟩
def st39 : State := ⟨524288,[223,126943,155383,262111,524287],⟨2711815494023379943424,2710607255133330773833⟩⟩
def st40 : State := ⟨524288,[223,126943,155383,524221,524287],⟨5423630988046759886848,5421204168818743935163⟩⟩
def st41 : State := ⟨131072,[223,3967,8191,19423,131071],⟨82758041199443968,82722194945316001⟩⟩
def st42 : State := ⟨262144,[223,3967,8191,19423,131071],⟨82758041199443968,82722194945316001⟩⟩
def st43 : State := ⟨262144,[223,3967,19423,131071,262111],⟨2648257318382206976,2647100139093117121⟩⟩
def st44 : State := ⟨262144,[223,3967,8191,131071,155383],⟨662064329595551744,661773300581168521⟩⟩
def st45 : State := ⟨262144,[223,3967,131071,155383,262111],⟨21186058547057655808,21176664825861392041⟩⟩
def st46 : State := ⟨524288,[223,3967,131071,155383,262111],⟨21186058547057655808,21176664825861392041⟩⟩
def st47 : State := ⟨524288,[223,3967,131071,155383,524221],⟨42372117094115311616,42353248858986783451⟩⟩
def st48 : State := ⟨524288,[223,3967,131071,155383,262111,524287],⟨11107596263519764248264704,11102650071556391648999767⟩⟩
def st49 : State := ⟨1048576,[223,3967,131071,155383,262111,524287],⟨11107596263519764248264704,11102650071556391648999767⟩⟩
def st50 : State := ⟨1048576,[223,3967,131071,155383,262111,1048573],⟨22215192527039528496529408,22205278966447957436607493⟩⟩
def st51 : State := ⟨524288,[223,3967,131071,155383,524221,524287],⟨22215192527039528496529408,22205257784531603735174437⟩⟩
def st52 : State := ⟨1048576,[223,3967,131071,155383,524221,524287],⟨22215192527039528496529408,22205257784531603735174437⟩⟩
def st53 : State := ⟨2097152,[223,3967,131071,155383,524221,524287],⟨22215192527039528496529408,22205257784531603735174437⟩⟩
def st54 : State := ⟨2097152,[131071,155383,524221,524287,1769281],⟨9907975867059629709452115968,9903539374407325532687966491⟩⟩
def st55 : State := ⟨2097152,[223,131071,155383,524221,524287,2031103],⟨11374178573844238590223056896,11369086388186411379209479333⟩⟩
def st56 : State := ⟨1048576,[223,3967,131071,155383,524221,1048573],⟨44430385054079056993058816,44410473215814348483565423⟩⟩
def st57 : State := ⟨2097152,[223,3967,131071,155383,524221,1048573],⟨44430385054079056993058816,44410473215814348483565423⟩⟩
def st58 : State := ⟨2097152,[131071,155383,524221,1048573,1769281],⟨19815951734119259418904231936,19807059859276336349722993489⟩⟩
def st59 : State := ⟨2097152,[223,131071,155383,524221,1048573,2031103],⟨22748357147688477180446113792,22738151091520083349638311407⟩⟩
def st60 : State := ⟨131072,[223,8191,19423,126943,131071],⟨2648257318382206976,2647089385667569729⟩⟩
def st61 : State := ⟨262144,[223,8191,19423,126943,131071],⟨2648257318382206976,2647089385667569729⟩⟩
def st62 : State := ⟨262144,[223,19423,126943,131071,262111],⟨84744234188230623232,84706537170884186209⟩⟩
def st63 : State := ⟨524288,[223,19423,126943,131071,262111],⟨84744234188230623232,84706537170884186209⟩⟩
def st64 : State := ⟨524288,[223,19423,126943,131071,524221],⟨169488468376461246464,169412751171290327299⟩⟩
def st65 : State := ⟨524288,[223,19423,126943,131071,262111,524287],⟨44430385054079056993058816,44410536253711357334957983⟩⟩
def st66 : State := ⟨524288,[223,19423,126943,131071,524221,524287],⟨88860770108158113986117632,88820903073342291828610813⟩⟩
def st67 : State := ⟨1048576,[223,19423,126943,131071,524221,524287],⟨88860770108158113986117632,88820903073342291828610813⟩⟩
def st68 : State := ⟨1048576,[223,19423,126943,131071,524221,1048573],⟨177721540216316227972235264,177641636733933412366894327⟩⟩
def st69 : State := ⟨16777216,[223,19423,126943,131071,524221,1048573],⟨177721540216316227972235264,177641636733933412366894327⟩⟩
def st70 : State := ⟨16777216,[126943,131071,524221,1048573,8662657],⟨79263806936477037675616927744,79228160837392030694226623593⟩⟩
def st71 : State := ⟨16777216,[223,19423,131071,524221,1048573,16248703],⟨22748357147688477180446113792,22738128102562362944992578967⟩⟩
def st72 : State := ⟨33554432,[223,19423,131071,524221,1048573,16248703],⟨22748357147688477180446113792,22738128102562362944992578967⟩⟩
def st73 : State := ⟨67108864,[223,19423,131071,524221,1048573,16248703],⟨22748357147688477180446113792,22738128102562362944992578967⟩⟩
def st74 : State := ⟨67108864,[223,19423,524221,1048573,16248703,67108351],⟨11647158859616500316388410261504,11641921415032456087936734149527⟩⟩
def st75 : State := ⟨134217728,[223,19423,524221,1048573,16248703,67108351],⟨11647158859616500316388410261504,11641921415032456087936734149527⟩⟩
def st76 : State := ⟨134217728,[19423,524221,1048573,16248703,67108351,116916223],⟨1361741834194507305086938245137900240896,1361129480308410188214918819717814076521⟩⟩
def st77 : State := ⟨268435456,[19423,524221,1048573,16248703,67108351,116916223],⟨1361741834194507305086938245137900240896,1361129480308410188214918819717814076521⟩⟩
def st78 : State := ⟨536870912,[19423,524221,1048573,16248703,67108351,116916223],⟨1361741834194507305086938245137900240896,1361129480308410188214918819717814076521⟩⟩
def st79 : State := ⟨536870912,[19423,524221,1048573,16248703,116916223,536866807],⟨10893934673556058440695505961103201927168,10889035822184716668022620560384675288497⟩⟩
def st80 : State := ⟨16777216,[131071,524221,1048573,8662657,16248703],⟨10145767287869060822478966751232,10141203963062275204756246673353⟩⟩
def st81 : State := ⟨262144,[223,8191,126943,131071,155383],⟨21186058547057655808,21176578799010656809⟩⟩
def st82 : State := ⟨524288,[223,8191,126943,131071,155383],⟨21186058547057655808,21176578799010656809⟩⟩
def st83 : State := ⟨1048576,[223,8191,126943,131071,155383],⟨21186058547057655808,21176578799010656809⟩⟩
def st84 : State := ⟨1048576,[223,126943,131071,155383,1048447],⟨2711815494023379943424,2710599500926178256553⟩⟩
def st85 : State := ⟨2097152,[223,126943,131071,155383,1048447],⟨2711815494023379943424,2710599500926178256553⟩⟩
def st86 : State := ⟨2097152,[223,126943,131071,155383,2096893],⟨5423630988046759886848,5421196416505170698107⟩⟩
def st87 : State := ⟨524288,[223,8191,126943,131071,155383,524287],⟨11107596263519764248264704,11102604968796900226420183⟩⟩
def st88 : State := ⟨4194304,[223,8191,126943,131071,155383,524287],⟨11107596263519764248264704,11102604968796900226420183⟩⟩
def st89 : State := ⟨4194304,[223,8191,126943,155383,524287,4194271],⟨355443080432632455944470528,355283274294700914081433783⟩⟩
def st90 : State := ⟨16777216,[223,8191,126943,155383,524287,4194271],⟨355443080432632455944470528,355283274294700914081433783⟩⟩
def st91 : State := ⟨16777216,[223,8191,155383,524287,4194271,16248703],⟨45496714295376954360892227584,45476256310959482813055744343⟩⟩
def st92 : State := ⟨33554432,[223,8191,155383,524287,4194271,16248703],⟨45496714295376954360892227584,45476256310959482813055744343⟩⟩
def st93 : State := ⟨33554432,[223,8191,155383,524287,16248703,33554167],⟨363973714363015634887137820672,363810039645206143461617579311⟩⟩
def st94 : State := ⟨268435456,[223,8191,155383,524287,16248703,33554167],⟨363973714363015634887137820672,363810039645206143461617579311⟩⟩
def st95 : State := ⟨536870912,[223,8191,155383,524287,16248703,33554167],⟨363973714363015634887137820672,363810039645206143461617579311⟩⟩
def st96 : State := ⟨1073741824,[223,8191,155383,524287,16248703,33554167],⟨363973714363015634887137820672,363810039645206143461617579311⟩⟩
def st97 : State := ⟨1073741824,[223,8191,155383,524287,16248703,1073733343],⟨11647158859616500316388410261504,11641921257804126871728934162519⟩⟩
def st98 : State := ⟨268435456,[155383,524287,16248703,33554167,233803903],⟨10389265702777918282218461953261568,10384593727216937074948616864402863⟩⟩
def st99 : State := ⟨1073741824,[155383,524287,16248703,33554167,233803903],⟨10389265702777918282218461953261568,10384593727216937074948616864402863⟩⟩
def st100 : State := ⟨2147483648,[155383,524287,16248703,33554167,233803903],⟨10389265702777918282218461953261568,10384593727216937074948616864402863⟩⟩
def st101 : State := ⟨2147483648,[155383,524287,33554167,233803903,2079833983],⟨1329826009955573540123963130017480704,1329227996444665013672214412032269743⟩⟩
def st102 : State := ⟨2147483648,[155383,524287,16248703,33554167,233803903,2147483647],⟨22310778211442807686544396208339357546840064,22300745209937151189880168081573564712481361⟩⟩
def st103 : State := ⟨2147483648,[155383,524287,33554167,233803903,2079833983,2147483647],⟨2855779611064679383877682714667437765995528192,2854495385499492257254111868117019309385392721⟩⟩
def st104 : State := ⟨1073741824,[155383,524287,16248703,233803903,1073733343],⟨332456502488893385030990782504370176,332306998961454532061702498501645527⟩⟩
def st105 : State := ⟨16777216,[223,8191,126943,155383,4194271,16777183],⟨11374178573844238590223056896,11369064099780069247971991447⟩⟩
def st106 : State := ⟨33554432,[223,8191,126943,155383,4194271,16777183],⟨11374178573844238590223056896,11369064099780069247971991447⟩⟩
def st107 : State := ⟨33554432,[223,8191,126943,155383,16777183,33554167],⟨90993428590753908721784455168,90952510087623118968234673519⟩⟩
def st108 : State := ⟨268435456,[223,8191,126943,155383,16777183,33554167],⟨90993428590753908721784455168,90952510087623118968234673519⟩⟩
def st109 : State := ⟨268435456,[126943,155383,16777183,33554167,233803903],⟨2597316425694479570554615488315392,2596148436837157515298083224108527⟩⟩
def st110 : State := ⟨536870912,[126943,155383,16777183,33554167,233803903],⟨2597316425694479570554615488315392,2596148436837157515298083224108527⟩⟩
def st111 : State := ⟨1073741824,[126943,155383,16777183,33554167,233803903],⟨2597316425694479570554615488315392,2596148436837157515298083224108527⟩⟩
def st112 : State := ⟨1073741824,[126943,155383,16777183,233803903,1073733343],⟨83114125622223346257747695626092544,83076749901417176755381367140309783⟩⟩
def st113 : State := ⟨268435456,[223,8191,155383,16777183,33554167,259979263],⟨186354541753864005062214564184064,186270739942969079753298494856079⟩⟩
def st114 : State := ⟨536870912,[223,8191,155383,16777183,33554167,259979263],⟨186354541753864005062214564184064,186270739942969079753298494856079⟩⟩
def st115 : State := ⟨1073741824,[223,8191,155383,16777183,33554167,259979263],⟨186354541753864005062214564184064,186270739942969079753298494856079⟩⟩
def st116 : State := ⟨1073741824,[223,8191,155383,16777183,259979263,1073733343],⟨5963345336123648161990866053890048,5960663672623666066546751351588791⟩⟩
def st117 : State := ⟨2147483648,[223,8191,155383,16777183,259979263,1073733343],⟨5963345336123648161990866053890048,5960663672623666066546751351588791⟩⟩
def st118 : State := ⟨2147483648,[8191,16777183,259979263,1073733343,1108813087],⟨42554432318578353283966820160559382528,42535295929481375443290776957431570399⟩⟩
def st119 : State := ⟨2147483648,[223,8191,155383,16777183,259979263,1073733343,2147483647],⟨12806186596702598133980639976087164869935104,12800427762226284463097962288512076141000777⟩⟩
def st120 : State := ⟨2147483648,[8191,16777183,259979263,1073733343,1108813087,2147483647],⟨91384947554069740284085846869358008511856902144,91343852428866918955534319382008712553381765153⟩⟩
def st121 : State := ⟨268435456,[155383,16777183,33554167,233803903,259979263],⟨5319304039822294160495852520069922816,5316911978191205988846229425146709007⟩⟩
def st122 : State := ⟨16777216,[223,8191,155383,4194271,16248703,16777183],⟨1455894857452062539548551282688,1455240115211462707906148754487⟩⟩
def st123 : State := ⟨262144,[223,126943,131071,155383,262111],⟨677953873505844985856,677647936221155202889⟩⟩
def st124 : State := ⟨16384,[223,607,3967,16381],⟨65011712,64983427⟩⟩
def st125 : State := ⟨131072,[223,607,3967,16381],⟨65011712,64983427⟩⟩
def st126 : State := ⟨131072,[223,607,16381,126943],⟨2080374784,2079453283⟩⟩
def st127 : State := ⟨131072,[223,607,3967,16381,131071],⟨8521215115264,8517442760317⟩⟩
def st128 : State := ⟨131072,[223,607,16381,126943,131071],⟨272678883688448,272556021256093⟩⟩
def st129 : State := ⟨8192,[223,607,7933,8191],⟨65011712,64979203⟩⟩

theorem closed129 : (visit cfg 53 st129).unresolved = 0 := by
  exact visit_lower cfg st129 52 (lower_decision _ _ rfl)

theorem closed128 : (visit cfg 51 st128).unresolved = 0 := by
  exact visit_lower cfg st128 50 (lower_decision _ _ rfl)

theorem closed127 : (visit cfg 51 st127).unresolved = 0 := by
  exact visit_upper cfg st127 50 (upper_decision cfg st127 131072 term131072 cap121 rfl rfl term131072_eq cap121_eq rfl)

theorem closed126 : (visit cfg 51 st126).unresolved = 0 := by
  exact visit_upper cfg st126 50 (upper_decision cfg st126 131072 term131072 cap120 rfl rfl term131072_eq cap120_eq rfl)

theorem closed125 : (visit cfg 51 st125).unresolved = 0 := by
  exact visit_upper cfg st125 50 (upper_decision cfg st125 131072 term131072 cap119 rfl rfl term131072_eq cap119_eq rfl)

theorem closed124 : (visit cfg 52 st124).unresolved = 0 := by
  have hstates : nextStates st124 65536 [(131071,1),(126943,3967)] = [some st125,some st126,some st127,some st128] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st124 = .children [some st125,some st126,some st127,some st128] :=
    (children_decision cfg st124 65536 term65536 cap118 _ rfl rfl term65536_eq cap118_eq rfl rfl WitegSlabs11621.slab_65536_223_607_3967_16381).trans (congrArg _ hstates)
  exact visit_children cfg st124 51 _ children (cons_closed _ _ _ closed125 (cons_closed _ _ _ closed126 (cons_closed _ _ _ closed127 (cons_closed _ _ _ closed128 (rfl)))))

theorem closed123 : (visit cfg 48 st123).unresolved = 0 := by
  exact visit_lower cfg st123 47 (lower_decision _ _ rfl)

theorem closed122 : (visit cfg 45 st122).unresolved = 0 := by
  exact visit_lower cfg st122 44 (lower_decision _ _ rfl)

theorem closed121 : (visit cfg 43 st121).unresolved = 0 := by
  exact visit_lower cfg st121 42 (lower_decision _ _ rfl)

theorem closed120 : (visit cfg 40 st120).unresolved = 0 := by
  exact visit_upper cfg st120 39 (upper_decision cfg st120 2147483648 term2147483648 cap117 rfl rfl term2147483648_eq cap117_eq rfl)

theorem closed119 : (visit cfg 40 st119).unresolved = 0 := by
  exact visit_upper cfg st119 39 (upper_decision cfg st119 2147483648 term2147483648 cap116 rfl rfl term2147483648_eq cap116_eq rfl)

theorem closed118 : (visit cfg 40 st118).unresolved = 0 := by
  exact visit_upper cfg st118 39 (upper_decision cfg st118 2147483648 term2147483648 cap115 rfl rfl term2147483648_eq cap115_eq rfl)

theorem closed117 : (visit cfg 40 st117).unresolved = 0 := by
  exact visit_upper cfg st117 39 (upper_decision cfg st117 2147483648 term2147483648 cap114 rfl rfl term2147483648_eq cap114_eq rfl)

theorem closed116 : (visit cfg 41 st116).unresolved = 0 := by
  have hstates : nextStates st116 1073741824 [(2147483647,1),(1108813087,34650409)] = [some st117,some st118,some st119,some st120] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st116 = .children [some st117,some st118,some st119,some st120] :=
    (children_decision cfg st116 1073741824 term1073741824 cap113 _ rfl rfl term1073741824_eq cap113_eq rfl rfl WitegSlabs11621.slab_1073741824_223_8191_155383_16777183_259979263_1073733343).trans (congrArg _ hstates)
  exact visit_children cfg st116 40 _ children (cons_closed _ _ _ closed117 (cons_closed _ _ _ closed118 (cons_closed _ _ _ closed119 (cons_closed _ _ _ closed120 (rfl)))))

theorem closed115 : (visit cfg 41 st115).unresolved = 0 := by
  exact visit_upper cfg st115 40 (upper_decision cfg st115 1073741824 term1073741824 cap112 rfl rfl term1073741824_eq cap112_eq rfl)

theorem closed114 : (visit cfg 42 st114).unresolved = 0 := by
  have hstates : nextStates st114 536870912 [(1073733343,33554167)] = [some st115,some st116] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st114 = .children [some st115,some st116] :=
    (children_decision cfg st114 536870912 term536870912 cap111 _ rfl rfl term536870912_eq cap111_eq rfl rfl WitegSlabs11621.slab_536870912_223_8191_155383_16777183_33554167_259979263).trans (congrArg _ hstates)
  exact visit_children cfg st114 41 _ children (cons_closed _ _ _ closed115 (cons_closed _ _ _ closed116 (rfl)))

theorem closed113 : (visit cfg 43 st113).unresolved = 0 := by
  have hstates : nextStates st113 268435456 [] = [some st114] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st113 = .children [some st114] :=
    (children_decision cfg st113 268435456 term268435456 cap110 _ rfl rfl term268435456_eq cap110_eq rfl rfl WitegSlabs11621.slab_268435456_223_8191_155383_16777183_33554167_259979263).trans (congrArg _ hstates)
  exact visit_children cfg st113 42 _ children (cons_closed _ _ _ closed114 (rfl))

theorem closed112 : (visit cfg 41 st112).unresolved = 0 := by
  exact visit_upper cfg st112 40 (upper_decision cfg st112 1073741824 term1073741824 cap109 rfl rfl term1073741824_eq cap109_eq rfl)

theorem closed111 : (visit cfg 41 st111).unresolved = 0 := by
  exact visit_upper cfg st111 40 (upper_decision cfg st111 1073741824 term1073741824 cap108 rfl rfl term1073741824_eq cap108_eq rfl)

theorem closed110 : (visit cfg 42 st110).unresolved = 0 := by
  have hstates : nextStates st110 536870912 [(1073733343,33554167)] = [some st111,some st112] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st110 = .children [some st111,some st112] :=
    (children_decision cfg st110 536870912 term536870912 cap107 _ rfl rfl term536870912_eq cap107_eq rfl rfl WitegSlabs11621.slab_536870912_126943_155383_16777183_33554167_233803903).trans (congrArg _ hstates)
  exact visit_children cfg st110 41 _ children (cons_closed _ _ _ closed111 (cons_closed _ _ _ closed112 (rfl)))

theorem closed109 : (visit cfg 43 st109).unresolved = 0 := by
  have hstates : nextStates st109 268435456 [] = [some st110] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st109 = .children [some st110] :=
    (children_decision cfg st109 268435456 term268435456 cap106 _ rfl rfl term268435456_eq cap106_eq rfl rfl WitegSlabs11621.slab_268435456_126943_155383_16777183_33554167_233803903).trans (congrArg _ hstates)
  exact visit_children cfg st109 42 _ children (cons_closed _ _ _ closed110 (rfl))

theorem closed108 : (visit cfg 43 st108).unresolved = 0 := by
  exact visit_upper cfg st108 42 (upper_decision cfg st108 268435456 term268435456 cap105 rfl rfl term268435456_eq cap105_eq rfl)

theorem closed107 : (visit cfg 44 st107).unresolved = 0 := by
  have hstates : nextStates st107 134217728 [(259979263,126943),(233803903,1826593)] = [some st108,some st109,some st113,some st121] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st107 = .children [some st108,some st109,some st113,some st121] :=
    (children_decision cfg st107 134217728 term134217728 cap104 _ rfl rfl term134217728_eq cap104_eq rfl rfl WitegSlabs11621.slab_134217728_223_8191_126943_155383_16777183_33554167).trans (congrArg _ hstates)
  exact visit_children cfg st107 43 _ children (cons_closed _ _ _ closed108 (cons_closed _ _ _ closed109 (cons_closed _ _ _ closed113 (cons_closed _ _ _ closed121 (rfl)))))

theorem closed106 : (visit cfg 44 st106).unresolved = 0 := by
  exact visit_upper cfg st106 43 (upper_decision cfg st106 33554432 term33554432 cap103 rfl rfl term33554432_eq cap103_eq rfl)

theorem closed105 : (visit cfg 45 st105).unresolved = 0 := by
  have hstates : nextStates st105 16777216 [(33554167,4194271)] = [some st106,some st107] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st105 = .children [some st106,some st107] :=
    (children_decision cfg st105 16777216 term16777216 cap102 _ rfl rfl term16777216_eq cap102_eq rfl rfl WitegSlabs11621.slab_16777216_223_8191_126943_155383_4194271_16777183).trans (congrArg _ hstates)
  exact visit_children cfg st105 44 _ children (cons_closed _ _ _ closed106 (cons_closed _ _ _ closed107 (rfl)))

theorem closed104 : (visit cfg 42 st104).unresolved = 0 := by
  exact visit_upper cfg st104 41 (upper_decision cfg st104 17179869184 term17179869184 cap101 rfl rfl term17179869184_eq cap101_eq rfl)

theorem closed103 : (visit cfg 41 st103).unresolved = 0 := by
  exact visit_upper cfg st103 40 (upper_decision cfg st103 17179869184 term17179869184 cap100 rfl rfl term17179869184_eq cap100_eq rfl)

theorem closed102 : (visit cfg 41 st102).unresolved = 0 := by
  exact visit_upper cfg st102 40 (upper_decision cfg st102 2147483648 term2147483648 cap99 rfl rfl term2147483648_eq cap99_eq rfl)

theorem closed101 : (visit cfg 41 st101).unresolved = 0 := by
  exact visit_upper cfg st101 40 (upper_decision cfg st101 2147483648 term2147483648 cap98 rfl rfl term2147483648_eq cap98_eq rfl)

theorem closed100 : (visit cfg 41 st100).unresolved = 0 := by
  exact visit_upper cfg st100 40 (upper_decision cfg st100 2147483648 term2147483648 cap97 rfl rfl term2147483648_eq cap97_eq rfl)

theorem closed99 : (visit cfg 42 st99).unresolved = 0 := by
  have hstates : nextStates st99 1073741824 [(2147483647,1),(2079833983,16248703)] = [some st100,some st101,some st102,some st103] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st99 = .children [some st100,some st101,some st102,some st103] :=
    (children_decision cfg st99 1073741824 term1073741824 cap96 _ rfl rfl term1073741824_eq cap96_eq rfl rfl WitegSlabs11621.slab_1073741824_155383_524287_16248703_33554167_233803903).trans (congrArg _ hstates)
  exact visit_children cfg st99 41 _ children (cons_closed _ _ _ closed100 (cons_closed _ _ _ closed101 (cons_closed _ _ _ closed102 (cons_closed _ _ _ closed103 (rfl)))))

theorem closed98 : (visit cfg 43 st98).unresolved = 0 := by
  have hstates : nextStates st98 536870912 [(1073733343,33554167)] = [some st99,some st104] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st98 = .children [some st99,some st104] :=
    (children_decision cfg st98 536870912 term536870912 cap95 _ rfl rfl term536870912_eq cap95_eq rfl rfl WitegSlabs11621.slab_536870912_155383_524287_16248703_33554167_233803903).trans (congrArg _ hstates)
  exact visit_children cfg st98 42 _ children (cons_closed _ _ _ closed99 (cons_closed _ _ _ closed104 (rfl)))

theorem closed97 : (visit cfg 41 st97).unresolved = 0 := by
  exact visit_upper cfg st97 40 (upper_decision cfg st97 1073741824 term1073741824 cap94 rfl rfl term1073741824_eq cap94_eq rfl)

theorem closed96 : (visit cfg 41 st96).unresolved = 0 := by
  exact visit_upper cfg st96 40 (upper_decision cfg st96 1073741824 term1073741824 cap93 rfl rfl term1073741824_eq cap93_eq rfl)

theorem closed95 : (visit cfg 42 st95).unresolved = 0 := by
  have hstates : nextStates st95 536870912 [(1073733343,33554167)] = [some st96,some st97] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st95 = .children [some st96,some st97] :=
    (children_decision cfg st95 536870912 term536870912 cap92 _ rfl rfl term536870912_eq cap92_eq rfl rfl WitegSlabs11621.slab_536870912_223_8191_155383_524287_16248703_33554167).trans (congrArg _ hstates)
  exact visit_children cfg st95 41 _ children (cons_closed _ _ _ closed96 (cons_closed _ _ _ closed97 (rfl)))

theorem closed94 : (visit cfg 43 st94).unresolved = 0 := by
  have hstates : nextStates st94 268435456 [] = [some st95] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st94 = .children [some st95] :=
    (children_decision cfg st94 268435456 term268435456 cap91 _ rfl rfl term268435456_eq cap91_eq rfl rfl WitegSlabs11621.slab_268435456_223_8191_155383_524287_16248703_33554167).trans (congrArg _ hstates)
  exact visit_children cfg st94 42 _ children (cons_closed _ _ _ closed95 (rfl))

theorem closed93 : (visit cfg 44 st93).unresolved = 0 := by
  have hstates : nextStates st93 134217728 [(233803903,1826593)] = [some st94,some st98] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st93 = .children [some st94,some st98] :=
    (children_decision cfg st93 134217728 term134217728 cap90 _ rfl rfl term134217728_eq cap90_eq rfl rfl WitegSlabs11621.slab_134217728_223_8191_155383_524287_16248703_33554167).trans (congrArg _ hstates)
  exact visit_children cfg st93 43 _ children (cons_closed _ _ _ closed94 (cons_closed _ _ _ closed98 (rfl)))

theorem closed92 : (visit cfg 44 st92).unresolved = 0 := by
  exact visit_upper cfg st92 43 (upper_decision cfg st92 33554432 term33554432 cap89 rfl rfl term33554432_eq cap89_eq rfl)

theorem closed91 : (visit cfg 45 st91).unresolved = 0 := by
  have hstates : nextStates st91 16777216 [(33554167,4194271)] = [some st92,some st93] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st91 = .children [some st92,some st93] :=
    (children_decision cfg st91 16777216 term16777216 cap88 _ rfl rfl term16777216_eq cap88_eq rfl rfl WitegSlabs11621.slab_16777216_223_8191_155383_524287_4194271_16248703).trans (congrArg _ hstates)
  exact visit_children cfg st91 44 _ children (cons_closed _ _ _ closed92 (cons_closed _ _ _ closed93 (rfl)))

theorem closed90 : (visit cfg 45 st90).unresolved = 0 := by
  exact visit_upper cfg st90 44 (upper_decision cfg st90 16777216 term16777216 cap87 rfl rfl term16777216_eq cap87_eq rfl)

theorem closed89 : (visit cfg 46 st89).unresolved = 0 := by
  have hstates : nextStates st89 8388608 [(16777183,524287),(16248703,126943)] = [some st90,some st91,some st105,some st122] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st89 = .children [some st90,some st91,some st105,some st122] :=
    (children_decision cfg st89 8388608 term8388608 cap86 _ rfl rfl term8388608_eq cap86_eq rfl rfl WitegSlabs11621.slab_8388608_223_8191_126943_155383_524287_4194271).trans (congrArg _ hstates)
  exact visit_children cfg st89 45 _ children (cons_closed _ _ _ closed90 (cons_closed _ _ _ closed91 (cons_closed _ _ _ closed105 (cons_closed _ _ _ closed122 (rfl)))))

theorem closed88 : (visit cfg 46 st88).unresolved = 0 := by
  exact visit_upper cfg st88 45 (upper_decision cfg st88 4194304 term4194304 cap85 rfl rfl term4194304_eq cap85_eq rfl)

theorem closed87 : (visit cfg 47 st87).unresolved = 0 := by
  have hstates : nextStates st87 2097152 [(4194271,131071)] = [some st88,some st89] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st87 = .children [some st88,some st89] :=
    (children_decision cfg st87 2097152 term2097152 cap84 _ rfl rfl term2097152_eq cap84_eq rfl rfl WitegSlabs11621.slab_2097152_223_8191_126943_131071_155383_524287).trans (congrArg _ hstates)
  exact visit_children cfg st87 46 _ children (cons_closed _ _ _ closed88 (cons_closed _ _ _ closed89 (rfl)))

theorem closed86 : (visit cfg 45 st86).unresolved = 0 := by
  exact visit_upper cfg st86 44 (upper_decision cfg st86 2097152 term2097152 cap83 rfl rfl term2097152_eq cap83_eq rfl)

theorem closed85 : (visit cfg 45 st85).unresolved = 0 := by
  exact visit_upper cfg st85 44 (upper_decision cfg st85 2097152 term2097152 cap82 rfl rfl term2097152_eq cap82_eq rfl)

theorem closed84 : (visit cfg 46 st84).unresolved = 0 := by
  have hstates : nextStates st84 1048576 [(2096893,1048447)] = [some st85,some st86] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st84 = .children [some st85,some st86] :=
    (children_decision cfg st84 1048576 term1048576 cap81 _ rfl rfl term1048576_eq cap81_eq rfl rfl WitegSlabs11621.slab_1048576_223_126943_131071_155383_1048447).trans (congrArg _ hstates)
  exact visit_children cfg st84 45 _ children (cons_closed _ _ _ closed85 (cons_closed _ _ _ closed86 (rfl)))

theorem closed83 : (visit cfg 46 st83).unresolved = 0 := by
  exact visit_upper cfg st83 45 (upper_decision cfg st83 1048576 term1048576 cap80 rfl rfl term1048576_eq cap80_eq rfl)

theorem closed82 : (visit cfg 47 st82).unresolved = 0 := by
  have hstates : nextStates st82 524288 [(1048447,8191)] = [some st83,some st84] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st82 = .children [some st83,some st84] :=
    (children_decision cfg st82 524288 term524288 cap79 _ rfl rfl term524288_eq cap79_eq rfl rfl WitegSlabs11621.slab_524288_223_8191_126943_131071_155383).trans (congrArg _ hstates)
  exact visit_children cfg st82 46 _ children (cons_closed _ _ _ closed83 (cons_closed _ _ _ closed84 (rfl)))

theorem closed81 : (visit cfg 48 st81).unresolved = 0 := by
  have hstates : nextStates st81 262144 [(524287,1)] = [some st82,some st87] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st81 = .children [some st82,some st87] :=
    (children_decision cfg st81 262144 term262144 cap78 _ rfl rfl term262144_eq cap78_eq rfl rfl WitegSlabs11621.slab_262144_223_8191_126943_131071_155383).trans (congrArg _ hstates)
  exact visit_children cfg st81 47 _ children (cons_closed _ _ _ closed82 (cons_closed _ _ _ closed87 (rfl)))

theorem closed80 : (visit cfg 45 st80).unresolved = 0 := by
  exact visit_lower cfg st80 44 (lower_decision _ _ rfl)

theorem closed79 : (visit cfg 40 st79).unresolved = 0 := by
  exact visit_upper cfg st79 39 (upper_decision cfg st79 536870912 term536870912 cap77 rfl rfl term536870912_eq cap77_eq rfl)

theorem closed78 : (visit cfg 40 st78).unresolved = 0 := by
  exact visit_upper cfg st78 39 (upper_decision cfg st78 536870912 term536870912 cap76 rfl rfl term536870912_eq cap76_eq rfl)

theorem closed77 : (visit cfg 41 st77).unresolved = 0 := by
  have hstates : nextStates st77 268435456 [(536866807,67108351)] = [some st78,some st79] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st77 = .children [some st78,some st79] :=
    (children_decision cfg st77 268435456 term268435456 cap75 _ rfl rfl term268435456_eq cap75_eq rfl rfl WitegSlabs11621.slab_268435456_19423_524221_1048573_16248703_67108351_116916223).trans (congrArg _ hstates)
  exact visit_children cfg st77 40 _ children (cons_closed _ _ _ closed78 (cons_closed _ _ _ closed79 (rfl)))

theorem closed76 : (visit cfg 42 st76).unresolved = 0 := by
  have hstates : nextStates st76 134217728 [] = [some st77] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st76 = .children [some st77] :=
    (children_decision cfg st76 134217728 term134217728 cap74 _ rfl rfl term134217728_eq cap74_eq rfl rfl WitegSlabs11621.slab_134217728_19423_524221_1048573_16248703_67108351_116916223).trans (congrArg _ hstates)
  exact visit_children cfg st76 41 _ children (cons_closed _ _ _ closed77 (rfl))

theorem closed75 : (visit cfg 42 st75).unresolved = 0 := by
  exact visit_upper cfg st75 41 (upper_decision cfg st75 134217728 term134217728 cap73 rfl rfl term134217728_eq cap73_eq rfl)

theorem closed74 : (visit cfg 43 st74).unresolved = 0 := by
  have hstates : nextStates st74 67108864 [(116916223,223)] = [some st75,some st76] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st74 = .children [some st75,some st76] :=
    (children_decision cfg st74 67108864 term67108864 cap72 _ rfl rfl term67108864_eq cap72_eq rfl rfl WitegSlabs11621.slab_67108864_223_19423_524221_1048573_16248703_67108351).trans (congrArg _ hstates)
  exact visit_children cfg st74 42 _ children (cons_closed _ _ _ closed75 (cons_closed _ _ _ closed76 (rfl)))

theorem closed73 : (visit cfg 43 st73).unresolved = 0 := by
  exact visit_upper cfg st73 42 (upper_decision cfg st73 67108864 term67108864 cap71 rfl rfl term67108864_eq cap71_eq rfl)

theorem closed72 : (visit cfg 44 st72).unresolved = 0 := by
  have hstates : nextStates st72 33554432 [(67108351,131071)] = [some st73,some st74] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st72 = .children [some st73,some st74] :=
    (children_decision cfg st72 33554432 term33554432 cap70 _ rfl rfl term33554432_eq cap70_eq rfl rfl WitegSlabs11621.slab_33554432_223_19423_131071_524221_1048573_16248703).trans (congrArg _ hstates)
  exact visit_children cfg st72 43 _ children (cons_closed _ _ _ closed73 (cons_closed _ _ _ closed74 (rfl)))

theorem closed71 : (visit cfg 45 st71).unresolved = 0 := by
  have hstates : nextStates st71 16777216 [] = [some st72] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st71 = .children [some st72] :=
    (children_decision cfg st71 16777216 term16777216 cap69 _ rfl rfl term16777216_eq cap69_eq rfl rfl WitegSlabs11621.slab_16777216_223_19423_131071_524221_1048573_16248703).trans (congrArg _ hstates)
  exact visit_children cfg st71 44 _ children (cons_closed _ _ _ closed72 (rfl))

theorem closed70 : (visit cfg 45 st70).unresolved = 0 := by
  exact visit_lower cfg st70 44 (lower_decision _ _ rfl)

theorem closed69 : (visit cfg 45 st69).unresolved = 0 := by
  exact visit_upper cfg st69 44 (upper_decision cfg st69 16777216 term16777216 cap68 rfl rfl term16777216_eq cap68_eq rfl)

theorem closed68 : (visit cfg 46 st68).unresolved = 0 := by
  have hstates : nextStates st68 8388608 [(16248703,126943),(8662657,4331329)] = [some st69,some st70,some st71,some st80] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st68 = .children [some st69,some st70,some st71,some st80] :=
    (children_decision cfg st68 8388608 term8388608 cap67 _ rfl rfl term8388608_eq cap67_eq rfl rfl WitegSlabs11621.slab_8388608_223_19423_126943_131071_524221_1048573).trans (congrArg _ hstates)
  exact visit_children cfg st68 45 _ children (cons_closed _ _ _ closed69 (cons_closed _ _ _ closed70 (cons_closed _ _ _ closed71 (cons_closed _ _ _ closed80 (rfl)))))

theorem closed67 : (visit cfg 46 st67).unresolved = 0 := by
  exact visit_upper cfg st67 45 (upper_decision cfg st67 1048576 term1048576 cap66 rfl rfl term1048576_eq cap66_eq rfl)

theorem closed66 : (visit cfg 47 st66).unresolved = 0 := by
  have hstates : nextStates st66 524288 [(1048573,524287)] = [some st67,some st68] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st66 = .children [some st67,some st68] :=
    (children_decision cfg st66 524288 term524288 cap65 _ rfl rfl term524288_eq cap65_eq rfl rfl WitegSlabs11621.slab_524288_223_19423_126943_131071_524221_524287).trans (congrArg _ hstates)
  exact visit_children cfg st66 46 _ children (cons_closed _ _ _ closed67 (cons_closed _ _ _ closed68 (rfl)))

theorem closed65 : (visit cfg 47 st65).unresolved = 0 := by
  exact visit_upper cfg st65 46 (upper_decision cfg st65 524288 term524288 cap64 rfl rfl term524288_eq cap64_eq rfl)

theorem closed64 : (visit cfg 47 st64).unresolved = 0 := by
  exact visit_upper cfg st64 46 (upper_decision cfg st64 524288 term524288 cap63 rfl rfl term524288_eq cap63_eq rfl)

theorem closed63 : (visit cfg 47 st63).unresolved = 0 := by
  exact visit_upper cfg st63 46 (upper_decision cfg st63 524288 term524288 cap62 rfl rfl term524288_eq cap62_eq rfl)

theorem closed62 : (visit cfg 48 st62).unresolved = 0 := by
  have hstates : nextStates st62 262144 [(524287,1),(524221,262111)] = [some st63,some st64,some st65,some st66] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st62 = .children [some st63,some st64,some st65,some st66] :=
    (children_decision cfg st62 262144 term262144 cap61 _ rfl rfl term262144_eq cap61_eq rfl rfl WitegSlabs11621.slab_262144_223_19423_126943_131071_262111).trans (congrArg _ hstates)
  exact visit_children cfg st62 47 _ children (cons_closed _ _ _ closed63 (cons_closed _ _ _ closed64 (cons_closed _ _ _ closed65 (cons_closed _ _ _ closed66 (rfl)))))

theorem closed61 : (visit cfg 48 st61).unresolved = 0 := by
  exact visit_upper cfg st61 47 (upper_decision cfg st61 262144 term262144 cap60 rfl rfl term262144_eq cap60_eq rfl)

theorem closed60 : (visit cfg 49 st60).unresolved = 0 := by
  have hstates : nextStates st60 131072 [(155383,19423),(262111,8191)] = [some st61,some st62,some st81,some st123] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st60 = .children [some st61,some st62,some st81,some st123] :=
    (children_decision cfg st60 131072 term131072 cap59 _ rfl rfl term131072_eq cap59_eq rfl rfl WitegSlabs11621.slab_131072_223_8191_19423_126943_131071).trans (congrArg _ hstates)
  exact visit_children cfg st60 48 _ children (cons_closed _ _ _ closed61 (cons_closed _ _ _ closed62 (cons_closed _ _ _ closed81 (cons_closed _ _ _ closed123 (rfl)))))

theorem closed59 : (visit cfg 45 st59).unresolved = 0 := by
  exact visit_upper cfg st59 44 (upper_decision cfg st59 2097152 term2097152 cap58 rfl rfl term2097152_eq cap58_eq rfl)

theorem closed58 : (visit cfg 45 st58).unresolved = 0 := by
  exact visit_upper cfg st58 44 (upper_decision cfg st58 2097152 term2097152 cap57 rfl rfl term2097152_eq cap57_eq rfl)

theorem closed57 : (visit cfg 45 st57).unresolved = 0 := by
  exact visit_upper cfg st57 44 (upper_decision cfg st57 2097152 term2097152 cap56 rfl rfl term2097152_eq cap56_eq rfl)

theorem closed56 : (visit cfg 46 st56).unresolved = 0 := by
  have hstates : nextStates st56 1048576 [(2031103,3967),(1769281,884641)] = [some st57,some st58,some st59] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st56 = .children [some st57,some st58,some st59] :=
    (children_decision cfg st56 1048576 term1048576 cap55 _ rfl rfl term1048576_eq cap55_eq rfl rfl WitegSlabs11621.slab_1048576_223_3967_131071_155383_524221_1048573).trans (congrArg _ hstates)
  exact visit_children cfg st56 45 _ children (cons_closed _ _ _ closed57 (cons_closed _ _ _ closed58 (cons_closed _ _ _ closed59 (rfl))))

theorem closed55 : (visit cfg 45 st55).unresolved = 0 := by
  exact visit_upper cfg st55 44 (upper_decision cfg st55 2097152 term2097152 cap54 rfl rfl term2097152_eq cap54_eq rfl)

theorem closed54 : (visit cfg 45 st54).unresolved = 0 := by
  exact visit_upper cfg st54 44 (upper_decision cfg st54 2097152 term2097152 cap53 rfl rfl term2097152_eq cap53_eq rfl)

theorem closed53 : (visit cfg 45 st53).unresolved = 0 := by
  exact visit_upper cfg st53 44 (upper_decision cfg st53 2097152 term2097152 cap52 rfl rfl term2097152_eq cap52_eq rfl)

theorem closed52 : (visit cfg 46 st52).unresolved = 0 := by
  have hstates : nextStates st52 1048576 [(2031103,3967),(1769281,884641)] = [some st53,some st54,some st55] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st52 = .children [some st53,some st54,some st55] :=
    (children_decision cfg st52 1048576 term1048576 cap51 _ rfl rfl term1048576_eq cap51_eq rfl rfl WitegSlabs11621.slab_1048576_223_3967_131071_155383_524221_524287).trans (congrArg _ hstates)
  exact visit_children cfg st52 45 _ children (cons_closed _ _ _ closed53 (cons_closed _ _ _ closed54 (cons_closed _ _ _ closed55 (rfl))))

theorem closed51 : (visit cfg 47 st51).unresolved = 0 := by
  have hstates : nextStates st51 524288 [(1048573,524287)] = [some st52,some st56] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st51 = .children [some st52,some st56] :=
    (children_decision cfg st51 524288 term524288 cap50 _ rfl rfl term524288_eq cap50_eq rfl rfl WitegSlabs11621.slab_524288_223_3967_131071_155383_524221_524287).trans (congrArg _ hstates)
  exact visit_children cfg st51 46 _ children (cons_closed _ _ _ closed52 (cons_closed _ _ _ closed56 (rfl)))

theorem closed50 : (visit cfg 46 st50).unresolved = 0 := by
  exact visit_upper cfg st50 45 (upper_decision cfg st50 1048576 term1048576 cap49 rfl rfl term1048576_eq cap49_eq rfl)

theorem closed49 : (visit cfg 46 st49).unresolved = 0 := by
  exact visit_upper cfg st49 45 (upper_decision cfg st49 1048576 term1048576 cap48 rfl rfl term1048576_eq cap48_eq rfl)

theorem closed48 : (visit cfg 47 st48).unresolved = 0 := by
  have hstates : nextStates st48 524288 [(1048573,524287)] = [some st49,some st50] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st48 = .children [some st49,some st50] :=
    (children_decision cfg st48 524288 term524288 cap47 _ rfl rfl term524288_eq cap47_eq rfl rfl WitegSlabs11621.slab_524288_223_3967_131071_155383_262111_524287).trans (congrArg _ hstates)
  exact visit_children cfg st48 46 _ children (cons_closed _ _ _ closed49 (cons_closed _ _ _ closed50 (rfl)))

theorem closed47 : (visit cfg 47 st47).unresolved = 0 := by
  exact visit_upper cfg st47 46 (upper_decision cfg st47 524288 term524288 cap46 rfl rfl term524288_eq cap46_eq rfl)

theorem closed46 : (visit cfg 47 st46).unresolved = 0 := by
  exact visit_upper cfg st46 46 (upper_decision cfg st46 524288 term524288 cap45 rfl rfl term524288_eq cap45_eq rfl)

theorem closed45 : (visit cfg 48 st45).unresolved = 0 := by
  have hstates : nextStates st45 262144 [(524287,1),(524221,262111)] = [some st46,some st47,some st48,some st51] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st45 = .children [some st46,some st47,some st48,some st51] :=
    (children_decision cfg st45 262144 term262144 cap44 _ rfl rfl term262144_eq cap44_eq rfl rfl WitegSlabs11621.slab_262144_223_3967_131071_155383_262111).trans (congrArg _ hstates)
  exact visit_children cfg st45 47 _ children (cons_closed _ _ _ closed46 (cons_closed _ _ _ closed47 (cons_closed _ _ _ closed48 (cons_closed _ _ _ closed51 (rfl)))))

theorem closed44 : (visit cfg 48 st44).unresolved = 0 := by
  exact visit_upper cfg st44 47 (upper_decision cfg st44 262144 term262144 cap43 rfl rfl term262144_eq cap43_eq rfl)

theorem closed43 : (visit cfg 48 st43).unresolved = 0 := by
  exact visit_upper cfg st43 47 (upper_decision cfg st43 262144 term262144 cap42 rfl rfl term262144_eq cap42_eq rfl)

theorem closed42 : (visit cfg 48 st42).unresolved = 0 := by
  exact visit_upper cfg st42 47 (upper_decision cfg st42 262144 term262144 cap41 rfl rfl term262144_eq cap41_eq rfl)

theorem closed41 : (visit cfg 49 st41).unresolved = 0 := by
  have hstates : nextStates st41 131072 [(155383,19423),(262111,8191)] = [some st42,some st43,some st44,some st45] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st41 = .children [some st42,some st43,some st44,some st45] :=
    (children_decision cfg st41 131072 term131072 cap40 _ rfl rfl term131072_eq cap40_eq rfl rfl WitegSlabs11621.slab_131072_223_3967_8191_19423_131071).trans (congrArg _ hstates)
  exact visit_children cfg st41 48 _ children (cons_closed _ _ _ closed42 (cons_closed _ _ _ closed43 (cons_closed _ _ _ closed44 (cons_closed _ _ _ closed45 (rfl)))))

theorem closed40 : (visit cfg 47 st40).unresolved = 0 := by
  exact visit_upper cfg st40 46 (upper_decision cfg st40 524288 term524288 cap39 rfl rfl term524288_eq cap39_eq rfl)

theorem closed39 : (visit cfg 47 st39).unresolved = 0 := by
  exact visit_upper cfg st39 46 (upper_decision cfg st39 524288 term524288 cap38 rfl rfl term524288_eq cap38_eq rfl)

theorem closed38 : (visit cfg 47 st38).unresolved = 0 := by
  exact visit_upper cfg st38 46 (upper_decision cfg st38 524288 term524288 cap37 rfl rfl term524288_eq cap37_eq rfl)

theorem closed37 : (visit cfg 47 st37).unresolved = 0 := by
  exact visit_upper cfg st37 46 (upper_decision cfg st37 524288 term524288 cap36 rfl rfl term524288_eq cap36_eq rfl)

theorem closed36 : (visit cfg 48 st36).unresolved = 0 := by
  have hstates : nextStates st36 262144 [(524287,1),(524221,262111)] = [some st37,some st38,some st39,some st40] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st36 = .children [some st37,some st38,some st39,some st40] :=
    (children_decision cfg st36 262144 term262144 cap35 _ rfl rfl term262144_eq cap35_eq rfl rfl WitegSlabs11621.slab_262144_223_126943_155383_262111).trans (congrArg _ hstates)
  exact visit_children cfg st36 47 _ children (cons_closed _ _ _ closed37 (cons_closed _ _ _ closed38 (cons_closed _ _ _ closed39 (cons_closed _ _ _ closed40 (rfl)))))

theorem closed35 : (visit cfg 48 st35).unresolved = 0 := by
  exact visit_upper cfg st35 47 (upper_decision cfg st35 262144 term262144 cap34 rfl rfl term262144_eq cap34_eq rfl)

theorem closed34 : (visit cfg 48 st34).unresolved = 0 := by
  exact visit_upper cfg st34 47 (upper_decision cfg st34 262144 term262144 cap33 rfl rfl term262144_eq cap33_eq rfl)

theorem closed33 : (visit cfg 48 st33).unresolved = 0 := by
  exact visit_upper cfg st33 47 (upper_decision cfg st33 262144 term262144 cap32 rfl rfl term262144_eq cap32_eq rfl)

theorem closed32 : (visit cfg 49 st32).unresolved = 0 := by
  have hstates : nextStates st32 131072 [(155383,19423),(262111,8191)] = [some st33,some st34,some st35,some st36] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st32 = .children [some st33,some st34,some st35,some st36] :=
    (children_decision cfg st32 131072 term131072 cap31 _ rfl rfl term131072_eq cap31_eq rfl rfl WitegSlabs11621.slab_131072_223_8191_19423_126943).trans (congrArg _ hstates)
  exact visit_children cfg st32 48 _ children (cons_closed _ _ _ closed33 (cons_closed _ _ _ closed34 (cons_closed _ _ _ closed35 (cons_closed _ _ _ closed36 (rfl)))))

theorem closed31 : (visit cfg 48 st31).unresolved = 0 := by
  exact visit_upper cfg st31 47 (upper_decision cfg st31 262144 term262144 cap30 rfl rfl term262144_eq cap30_eq rfl)

theorem closed30 : (visit cfg 48 st30).unresolved = 0 := by
  exact visit_upper cfg st30 47 (upper_decision cfg st30 262144 term262144 cap29 rfl rfl term262144_eq cap29_eq rfl)

theorem closed29 : (visit cfg 48 st29).unresolved = 0 := by
  exact visit_upper cfg st29 47 (upper_decision cfg st29 262144 term262144 cap28 rfl rfl term262144_eq cap28_eq rfl)

theorem closed28 : (visit cfg 48 st28).unresolved = 0 := by
  exact visit_upper cfg st28 47 (upper_decision cfg st28 262144 term262144 cap27 rfl rfl term262144_eq cap27_eq rfl)

theorem closed27 : (visit cfg 49 st27).unresolved = 0 := by
  have hstates : nextStates st27 131072 [(155383,19423),(262111,8191)] = [some st28,some st29,some st30,some st31] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st27 = .children [some st28,some st29,some st30,some st31] :=
    (children_decision cfg st27 131072 term131072 cap26 _ rfl rfl term131072_eq cap26_eq rfl rfl WitegSlabs11621.slab_131072_223_3967_8191_19423).trans (congrArg _ hstates)
  exact visit_children cfg st27 48 _ children (cons_closed _ _ _ closed28 (cons_closed _ _ _ closed29 (cons_closed _ _ _ closed30 (cons_closed _ _ _ closed31 (rfl)))))

theorem closed26 : (visit cfg 50 st26).unresolved = 0 := by
  have hstates : nextStates st26 65536 [(131071,1),(126943,3967)] = [some st27,some st32,some st41,some st60] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st26 = .children [some st27,some st32,some st41,some st60] :=
    (children_decision cfg st26 65536 term65536 cap25 _ rfl rfl term65536_eq cap25_eq rfl rfl WitegSlabs11621.slab_65536_223_3967_8191_19423).trans (congrArg _ hstates)
  exact visit_children cfg st26 49 _ children (cons_closed _ _ _ closed27 (cons_closed _ _ _ closed32 (cons_closed _ _ _ closed41 (cons_closed _ _ _ closed60 (rfl)))))

theorem closed25 : (visit cfg 51 st25).unresolved = 0 := by
  have hstates : nextStates st25 32768 [] = [some st26] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st25 = .children [some st26] :=
    (children_decision cfg st25 32768 term32768 cap24 _ rfl rfl term32768_eq cap24_eq rfl rfl WitegSlabs11621.slab_32768_223_3967_8191_19423).trans (congrArg _ hstates)
  exact visit_children cfg st25 50 _ children (cons_closed _ _ _ closed26 (rfl))

theorem closed24 : (visit cfg 51 st24).unresolved = 0 := by
  exact visit_upper cfg st24 50 (upper_decision cfg st24 32768 term32768 cap23 rfl rfl term32768_eq cap23_eq rfl)

theorem closed23 : (visit cfg 52 st23).unresolved = 0 := by
  have hstates : nextStates st23 16384 [(19423,607)] = [some st24,some st25] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st23 = .children [some st24,some st25] :=
    (children_decision cfg st23 16384 term16384 cap22 _ rfl rfl term16384_eq cap22_eq rfl rfl WitegSlabs11621.slab_16384_223_607_3967_8191).trans (congrArg _ hstates)
  exact visit_children cfg st23 51 _ children (cons_closed _ _ _ closed24 (cons_closed _ _ _ closed25 (rfl)))

theorem closed22 : (visit cfg 53 st22).unresolved = 0 := by
  have hstates : nextStates st22 8192 [(16381,8191)] = [some st23,some st124] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st22 = .children [some st23,some st124] :=
    (children_decision cfg st22 8192 term8192 cap21 _ rfl rfl term8192_eq cap21_eq rfl rfl WitegSlabs11621.slab_8192_223_607_3967_8191).trans (congrArg _ hstates)
  exact visit_children cfg st22 52 _ children (cons_closed _ _ _ closed23 (cons_closed _ _ _ closed124 (rfl)))

theorem closed21 : (visit cfg 49 st21).unresolved = 0 := by
  exact visit_lower cfg st21 48 (lower_decision _ _ rfl)

theorem closed20 : (visit cfg 49 st20).unresolved = 0 := by
  exact visit_upper cfg st20 48 (upper_decision cfg st20 262144 term262144 cap20 rfl rfl term262144_eq cap20_eq rfl)

theorem closed19 : (visit cfg 50 st19).unresolved = 0 := by
  have hstates : nextStates st19 131072 [(155383,19423)] = [some st20,some st21] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st19 = .children [some st20,some st21] :=
    (children_decision cfg st19 131072 term131072 cap19 _ rfl rfl term131072_eq cap19_eq rfl rfl WitegSlabs11621.slab_131072_223_19423_63463).trans (congrArg _ hstates)
  exact visit_children cfg st19 49 _ children (cons_closed _ _ _ closed20 (cons_closed _ _ _ closed21 (rfl)))

theorem closed18 : (visit cfg 46 st18).unresolved = 0 := by
  exact visit_upper cfg st18 45 (upper_decision cfg st18 1048576 term1048576 cap18 rfl rfl term1048576_eq cap18_eq rfl)

theorem closed17 : (visit cfg 46 st17).unresolved = 0 := by
  exact visit_upper cfg st17 45 (upper_decision cfg st17 1048576 term1048576 cap17 rfl rfl term1048576_eq cap17_eq rfl)

theorem closed16 : (visit cfg 46 st16).unresolved = 0 := by
  exact visit_upper cfg st16 45 (upper_decision cfg st16 1048576 term1048576 cap16 rfl rfl term1048576_eq cap16_eq rfl)

theorem closed15 : (visit cfg 46 st15).unresolved = 0 := by
  exact visit_upper cfg st15 45 (upper_decision cfg st15 1048576 term1048576 cap15 rfl rfl term1048576_eq cap15_eq rfl)

theorem closed14 : (visit cfg 47 st14).unresolved = 0 := by
  have hstates : nextStates st14 524288 [(1048573,524287),(1015423,7933)] = [some st15,some st16,some st17,some st18] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st14 = .children [some st15,some st16,some st17,some st18] :=
    (children_decision cfg st14 524288 term524288 cap14 _ rfl rfl term524288_eq cap14_eq rfl rfl WitegSlabs11621.slab_524288_223_7933_131071_155383_524287).trans (congrArg _ hstates)
  exact visit_children cfg st14 46 _ children (cons_closed _ _ _ closed15 (cons_closed _ _ _ closed16 (cons_closed _ _ _ closed17 (cons_closed _ _ _ closed18 (rfl)))))

theorem closed13 : (visit cfg 47 st13).unresolved = 0 := by
  exact visit_upper cfg st13 46 (upper_decision cfg st13 524288 term524288 cap13 rfl rfl term524288_eq cap13_eq rfl)

theorem closed12 : (visit cfg 48 st12).unresolved = 0 := by
  have hstates : nextStates st12 262144 [(524287,1)] = [some st13,some st14] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st12 = .children [some st13,some st14] :=
    (children_decision cfg st12 262144 term262144 cap12 _ rfl rfl term262144_eq cap12_eq rfl rfl WitegSlabs11621.slab_262144_223_7933_131071_155383).trans (congrArg _ hstates)
  exact visit_children cfg st12 47 _ children (cons_closed _ _ _ closed13 (cons_closed _ _ _ closed14 (rfl)))

theorem closed11 : (visit cfg 48 st11).unresolved = 0 := by
  exact visit_upper cfg st11 47 (upper_decision cfg st11 262144 term262144 cap11 rfl rfl term262144_eq cap11_eq rfl)

theorem closed10 : (visit cfg 49 st10).unresolved = 0 := by
  have hstates : nextStates st10 131072 [(155383,19423)] = [some st11,some st12] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st10 = .children [some st11,some st12] :=
    (children_decision cfg st10 131072 term131072 cap10 _ rfl rfl term131072_eq cap10_eq rfl rfl WitegSlabs11621.slab_131072_223_7933_19423_131071).trans (congrArg _ hstates)
  exact visit_children cfg st10 48 _ children (cons_closed _ _ _ closed11 (cons_closed _ _ _ closed12 (rfl)))

theorem closed9 : (visit cfg 49 st9).unresolved = 0 := by
  exact visit_upper cfg st9 48 (upper_decision cfg st9 131072 term131072 cap9 rfl rfl term131072_eq cap9_eq rfl)

theorem closed8 : (visit cfg 50 st8).unresolved = 0 := by
  have hstates : nextStates st8 65536 [(131071,1)] = [some st9,some st10] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st8 = .children [some st9,some st10] :=
    (children_decision cfg st8 65536 term65536 cap8 _ rfl rfl term65536_eq cap8_eq rfl rfl WitegSlabs11621.slab_65536_223_7933_19423).trans (congrArg _ hstates)
  exact visit_children cfg st8 49 _ children (cons_closed _ _ _ closed9 (cons_closed _ _ _ closed10 (rfl)))

theorem closed7 : (visit cfg 51 st7).unresolved = 0 := by
  have hstates : nextStates st7 32768 [(63463,7933)] = [some st8,some st19] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st7 = .children [some st8,some st19] :=
    (children_decision cfg st7 32768 term32768 cap7 _ rfl rfl term32768_eq cap7_eq rfl rfl WitegSlabs11621.slab_32768_223_7933_19423).trans (congrArg _ hstates)
  exact visit_children cfg st7 50 _ children (cons_closed _ _ _ closed8 (cons_closed _ _ _ closed19 (rfl)))

theorem closed6 : (visit cfg 51 st6).unresolved = 0 := by
  exact visit_upper cfg st6 50 (upper_decision cfg st6 32768 term32768 cap6 rfl rfl term32768_eq cap6_eq rfl)

theorem closed5 : (visit cfg 52 st5).unresolved = 0 := by
  have hstates : nextStates st5 16384 [(19423,607)] = [some st6,some st7] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st5 = .children [some st6,some st7] :=
    (children_decision cfg st5 16384 term16384 cap5 _ rfl rfl term16384_eq cap5_eq rfl rfl WitegSlabs11621.slab_16384_223_607_7933).trans (congrArg _ hstates)
  exact visit_children cfg st5 51 _ children (cons_closed _ _ _ closed6 (cons_closed _ _ _ closed7 (rfl)))

theorem closed4 : (visit cfg 53 st4).unresolved = 0 := by
  have hstates : nextStates st4 8192 [] = [some st5] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st4 = .children [some st5] :=
    (children_decision cfg st4 8192 term8192 cap4 _ rfl rfl term8192_eq cap4_eq rfl rfl WitegSlabs11621.slab_8192_223_607_7933).trans (congrArg _ hstates)
  exact visit_children cfg st4 52 _ children (cons_closed _ _ _ closed5 (rfl))

theorem closed3 : (visit cfg 53 st3).unresolved = 0 := by
  exact visit_upper cfg st3 52 (upper_decision cfg st3 8192 term8192 cap3 rfl rfl term8192_eq cap3_eq rfl)

theorem closed2 : (visit cfg 54 st2).unresolved = 0 := by
  have hstates : nextStates st2 4096 [(8191,1),(7933,3967)] = [some st3,some st4,some st22,some st129] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st2 = .children [some st3,some st4,some st22,some st129] :=
    (children_decision cfg st2 4096 term4096 cap2 _ rfl rfl term4096_eq cap2_eq rfl rfl WitegSlabs11621.slab_4096_223_607_3967).trans (congrArg _ hstates)
  exact visit_children cfg st2 53 _ children (cons_closed _ _ _ closed3 (cons_closed _ _ _ closed4 (cons_closed _ _ _ closed22 (cons_closed _ _ _ closed129 (rfl)))))

theorem closed1 : (visit cfg 54 st1).unresolved = 0 := by
  exact visit_upper cfg st1 53 (upper_decision cfg st1 4096 term4096 cap1 rfl rfl term4096_eq cap1_eq rfl)

theorem closed0 : (visit cfg 55 st0).unresolved = 0 := by
  have hstates : nextStates st0 2048 [(3967,31)] = [some st1,some st2] := (next_checked _ _ _).trans rfl
  have children : dispatch cfg st0 = .children [some st1,some st2] :=
    (children_decision cfg st0 2048 term2048 cap0 _ rfl rfl term2048_eq cap0_eq rfl rfl WitegSlabs11621.slab_2048_31_223_607).trans (congrArg _ hstates)
  exact visit_children cfg st0 54 _ children (cons_closed _ _ _ closed1 (cons_closed _ _ _ closed2 (rfl)))

theorem rejected : (searchMode 11621 53 .ordinary).unresolved = 0 := by
  exact search_closed config_eq rfl closed0
#print axioms rejected
end WitegRow11621
