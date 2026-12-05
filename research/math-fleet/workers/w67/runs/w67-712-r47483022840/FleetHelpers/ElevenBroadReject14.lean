import FleetHelpers.ElevenBroadData

namespace FleetHelpers.ElevenBroadCases
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases (Stage Relabel)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Case14
private def t0 := Certificate.leaf (weights 30 2735599508757642319090726208567371783335633567697307550519104643273573416299200335697128469151056477299026888951272357479244691605221862633998331842116310939381787544678751090553112738060384722335859360926768578560)
private def t1 := Certificate.leaf (weights 36 721667422550919990112359410660198509322241045950672591764511309046661551325303090140569760633636561441180070898190453924448511508942641007234955365715624584923308892144515761453132730011983218649701164310015613348272483234702060287843936291229860836415733760)
private def t2 := Certificate.split 25 t0 t1
private def t3 := Certificate.leaf (weights 30 13508686834353683923304249135784028571498648034645767258917037625418887686754011709940333078960229457726285651890807618671810237302213897634830148335156522563387072643815051781155907215242377267614645194514860384256)
private def t4 := Certificate.leaf (weights 32 1149128127995823087326611628440088525481402129885355036854029734212935154787741116985585419105378527569890498368799836415062264019099184837169240742978340088779315591584353485241756919326800900547778283229595030002203644512972800)
private def t5 := Certificate.split 31 t3 t4
private def t6 := Certificate.leaf (weights 29 644634285884116657797673763606325057723943795492197932116252625686476081791779892726288104565704699361456932564720717238996267412592049102458596517180711499443414698034276261516271824610310838114300402368512)
private def t7 := Certificate.split 33 t5 t6
private def t8 := Certificate.split 32 t2 t7
private def t9 := Certificate.leaf (weights 33 63791417417707839173066381726777237256021320485342099754703983830647083667293337262116498301145836127761038855643024051874289347759203770163867601269847779036696235333865966455948352762072176570996770564919224769109201273171475238559744)
private def t10 := Certificate.leaf (weights 30 5429117929048773891392310766291166417884918628160116723831232649134842497422350812176399854143467650617686339533660032230303388900070992286946367765826614412077780861736054224084591227296903978284858276963759964160)
private def t11 := Certificate.leaf (weights 29 323600645636191874476329218634162933573192407666598740411657104063830018960156324785014064350383538602777808366375338594256670150716159160063511455189169431507620554663630708929832325625382184553980476014592)
private def t12 := Certificate.split 33 t10 t11
private def t13 := Certificate.split 34 t9 t12
private def t14 := Certificate.leaf (weights 31 181448417909315932230263275613268958854678256371052384372273320971433880167861129350507950759410375865287101582724789819220046767494333233843052030091572648047498471305598155420754931156918369841032644780976256157034299392)
private def t15 := Certificate.leaf (weights 28 19290438071228602751991867177615040580499328293130597923299399525755143557661028489070159858926559986716383104209562809691161565295901742681923749052155437669020348901481266643877088692019742638112768)
private def t16 := Certificate.leaf (weights 32 2286411392133368616115028087049489473102337389552555799692565117273075947704902777788684040481270253588220003539762018144023444768094471885055051222725550833806834156156305270812252768199236365869104007646669433045254732427321344)
private def t17 := Certificate.split 33 t15 t16
private def t18 := Certificate.leaf (weights 32 1528345917415769959615502843299837423838589530040571919478546972700733167722131754579363393896315875189838247305860548129952852335044507965969003777815367791620130229547042591862620611357936848518814856993843849821476357303984128)
private def t19 := Certificate.leaf (weights 31 91096518188099875873909772324662418507559332292583315699526090486056136427514489459054905547470984474644658389271812047770188795793440043584952226089040193756301564057396970834115091193187841414564334590482424589226885120)
private def t20 := Certificate.split 33 t18 t19
private def t21 := Certificate.split 26 t17 t20
private def t22 := Certificate.leaf (weights 24 122698012207968117358282189870607295731312251796901659112162071742774404074369044499702995696550466514081871558692107805746160688794626361453933057867604082768488576335872)
private def t23 := Certificate.leaf (weights 32 1528253425194765644304489473365220498555638168051477800993966844323076266555354339725413704932948549063998623896152156977326242116600145140255613768770196880747573184246609828246643373537170459495082875499550591596402560242565120)
private def t24 := Certificate.split 20 t22 t23
private def t25 := Certificate.split 24 t21 t24
private def t26 := Certificate.split 25 t14 t25
private def t27 := Certificate.split 35 t13 t26
private def t28 := Certificate.split 29 t8 t27
private def t29 := Certificate.leaf (weights 24 122668524509819281579099103516928784666880700494884550627148832779710544978540295252104221499498114184440939530879252217293516754929824528342984832901500433502095984836608)
private def t30 := Certificate.leaf (weights 28 9718801795248980157190210753294705126206960203234480709689125162811892266539103184989944084107937699892023853148249573066607438996486800376071467920098091113516648968415021268677709971928259923812352)
private def t31 := Certificate.split 32 t29 t30
private def t32 := Certificate.leaf (weights 30 10815497253446769954259901998715243462388172672366992869265426496355772358409301571062558860140660275716451721370724042847193969970226919144948451059568405997515419356098792006024693616267278046646016315424537362432)
private def t33 := Certificate.leaf (weights 30 10815497253446769956594161375913423366672098160363944662433487185066895483008569160087720327592270810482381352908768095616288904331535960218212066371950078623673192045576869760828976875467211524998784112998286917632)
private def t34 := Certificate.split 24 t32 t33
private def t35 := Certificate.leaf (weights 19 46869211259411248150887154193813497504762776966035960778360318672575657443193862395583076939803699319499085695806313102723881940033536)
private def t36 := Certificate.leaf (weights 26 34536420129176333078689434006097981169295298862787111473033975969043473605956347091370038342179671151212136337901264160910404576295810500793888134277448690957628470379582347613696966656)
private def t37 := Certificate.leaf (weights 29 323620250748078121163566341693098013277200512847490627621670486303700386920245856524819217269190557248161810335588954928561384751668614362971454251045261744196494504702395137683770429554940842802009002229760)
private def t38 := Certificate.split 31 t36 t37
private def t39 := Certificate.split 32 t35 t38
private def t40 := Certificate.split 33 t34 t39
private def t41 := Certificate.split 34 t31 t40
private def t42 := Certificate.leaf (weights 30 5429446848382767097714580536279282338883035459278906983902347236859029413115011633875781165860561666007318943193432204825200187089758756899529709844377260361232103240530728287996381303560804218735643678871423827968)
private def t43 := Certificate.leaf (weights 28 9721137765680610586421545977007885828059265108010334103696514525490725989541996439121769822393679646014106330255315848202163484548508165785762004276074819655443963404963164133455780494818712334901248)
private def t44 := Certificate.split 29 t42 t43
private def t45 := Certificate.leaf (weights 36 361313917700592882271154151967919342081552624308481552977240808438472233300642880283744007247086038152960064946448975674455230509478785312713699999141999300018932769760225899351525847501786715230619119865390976835479733229941325043766837718247859984319692800)
private def t46 := Certificate.split 20 t44 t45
private def t47 := Certificate.leaf (weights 32 1528160820217282125577339055783849427085660725371648429734520034319811824914730055022164563046516613225387386266687928586620820535591051573882227440519856001611548879632731957143803102443461134847657820424732125199456840997445632)
private def t48 := Certificate.leaf (weights 32 2286318854838455362534523009856779133210656051085201435011496636450428282575084408876318621777053044895135074077302249765470389789655450226450304804441575932306982953901469710734768685988874941857526351175391255731841161094021120)
private def t49 := Certificate.leaf (weights 27 1149730091569547210635676834806592483624371387731340048233156526076784134983867067417752865089607649756225432782642354688103684588532911530545604946819726601080370539645141119165598055983497216)
private def t50 := Certificate.split 32 t48 t49
private def t51 := Certificate.split 33 t47 t50
private def t52 := Certificate.split 34 t46 t51
private def t53 := Certificate.leaf (weights 31 136264197266132940873693329268131374588807206731424072722443161939407196814585785906625142939955053142000930840070081581580913811398794118716183328198865082016536185279291168546964580661596726972435716910145594466634883072)
private def t54 := Certificate.leaf (weights 26 34532270610886817507360708834488137670227921895059051551771145867055746534070322864272647902764019345042573435973663002039741478860368950937037648244923752272712281304933043984981323776)
private def t55 := Certificate.leaf (weights 33 38356513513118368416359711724079069390195587712497224717875115647631084406270016929628733383220716273072293635489166227340262536781050116013418250580684460850797756115995494862929093819938061019726686586182205284018775889325569270112256)
private def t56 := Certificate.split 5 t54 t55
private def t57 := Certificate.split 34 t53 t56
private def t58 := Certificate.split 11 t52 t57
private def t59 := Certificate.split 9 t41 t58
private def t60 := Certificate.split 7 t28 t59
private def cx60 : List Row := (stage .c14).model.input
private def cx59 : List Row := ((splitRow 7).flip :: cx60)
private def cx58 : List Row := ((splitRow 9).flip :: cx59)
private def cx57 : List Row := ((splitRow 11).flip :: cx58)
private def cx56 : List Row := ((splitRow 34).flip :: cx57)
private def cx55 : List Row := ((splitRow 5).flip :: cx56)
private def cx54 : List Row := (splitRow 5 :: cx56)
private def cx53 : List Row := (splitRow 34 :: cx57)
private def cx52 : List Row := (splitRow 11 :: cx58)
private def cx51 : List Row := ((splitRow 34).flip :: cx52)
private def cx50 : List Row := ((splitRow 33).flip :: cx51)
private def cx49 : List Row := ((splitRow 32).flip :: cx50)
private def cx48 : List Row := (splitRow 32 :: cx50)
private def cx47 : List Row := (splitRow 33 :: cx51)
private def cx46 : List Row := (splitRow 34 :: cx52)
private def cx45 : List Row := ((splitRow 20).flip :: cx46)
private def cx44 : List Row := (splitRow 20 :: cx46)
private def cx43 : List Row := ((splitRow 29).flip :: cx44)
private def cx42 : List Row := (splitRow 29 :: cx44)
private def cx41 : List Row := (splitRow 9 :: cx59)
private def cx40 : List Row := ((splitRow 34).flip :: cx41)
private def cx39 : List Row := ((splitRow 33).flip :: cx40)
private def cx38 : List Row := ((splitRow 32).flip :: cx39)
private def cx37 : List Row := ((splitRow 31).flip :: cx38)
private def cx36 : List Row := (splitRow 31 :: cx38)
private def cx35 : List Row := (splitRow 32 :: cx39)
private def cx34 : List Row := (splitRow 33 :: cx40)
private def cx33 : List Row := ((splitRow 24).flip :: cx34)
private def cx32 : List Row := (splitRow 24 :: cx34)
private def cx31 : List Row := (splitRow 34 :: cx41)
private def cx30 : List Row := ((splitRow 32).flip :: cx31)
private def cx29 : List Row := (splitRow 32 :: cx31)
private def cx28 : List Row := (splitRow 7 :: cx60)
private def cx27 : List Row := ((splitRow 29).flip :: cx28)
private def cx26 : List Row := ((splitRow 35).flip :: cx27)
private def cx25 : List Row := ((splitRow 25).flip :: cx26)
private def cx24 : List Row := ((splitRow 24).flip :: cx25)
private def cx23 : List Row := ((splitRow 20).flip :: cx24)
private def cx22 : List Row := (splitRow 20 :: cx24)
private def cx21 : List Row := (splitRow 24 :: cx25)
private def cx20 : List Row := ((splitRow 26).flip :: cx21)
private def cx19 : List Row := ((splitRow 33).flip :: cx20)
private def cx18 : List Row := (splitRow 33 :: cx20)
private def cx17 : List Row := (splitRow 26 :: cx21)
private def cx16 : List Row := ((splitRow 33).flip :: cx17)
private def cx15 : List Row := (splitRow 33 :: cx17)
private def cx14 : List Row := (splitRow 25 :: cx26)
private def cx13 : List Row := (splitRow 35 :: cx27)
private def cx12 : List Row := ((splitRow 34).flip :: cx13)
private def cx11 : List Row := ((splitRow 33).flip :: cx12)
private def cx10 : List Row := (splitRow 33 :: cx12)
private def cx9 : List Row := (splitRow 34 :: cx13)
private def cx8 : List Row := (splitRow 29 :: cx28)
private def cx7 : List Row := ((splitRow 32).flip :: cx8)
private def cx6 : List Row := ((splitRow 33).flip :: cx7)
private def cx5 : List Row := (splitRow 33 :: cx7)
private def cx4 : List Row := ((splitRow 31).flip :: cx5)
private def cx3 : List Row := (splitRow 31 :: cx5)
private def cx2 : List Row := (splitRow 32 :: cx8)
private def cx1 : List Row := ((splitRow 25).flip :: cx2)
private def cx0 : List Row := (splitRow 25 :: cx2)
private theorem v0 : check cx0 t0 = true := by decide +kernel
private theorem v1 : check cx1 t1 = true := by decide +kernel
private theorem v2 : check cx2 t2 = true := Bool.and_eq_true_iff.mpr ⟨v0,v1⟩
private theorem v3 : check cx3 t3 = true := by decide +kernel
private theorem v4 : check cx4 t4 = true := by decide +kernel
private theorem v5 : check cx5 t5 = true := Bool.and_eq_true_iff.mpr ⟨v3,v4⟩
private theorem v6 : check cx6 t6 = true := by decide +kernel
private theorem v7 : check cx7 t7 = true := Bool.and_eq_true_iff.mpr ⟨v5,v6⟩
private theorem v8 : check cx8 t8 = true := Bool.and_eq_true_iff.mpr ⟨v2,v7⟩
private theorem v9 : check cx9 t9 = true := by decide +kernel
private theorem v10 : check cx10 t10 = true := by decide +kernel
private theorem v11 : check cx11 t11 = true := by decide +kernel
private theorem v12 : check cx12 t12 = true := Bool.and_eq_true_iff.mpr ⟨v10,v11⟩
private theorem v13 : check cx13 t13 = true := Bool.and_eq_true_iff.mpr ⟨v9,v12⟩
private theorem v14 : check cx14 t14 = true := by decide +kernel
private theorem v15 : check cx15 t15 = true := by decide +kernel
private theorem v16 : check cx16 t16 = true := by decide +kernel
private theorem v17 : check cx17 t17 = true := Bool.and_eq_true_iff.mpr ⟨v15,v16⟩
private theorem v18 : check cx18 t18 = true := by decide +kernel
private theorem v19 : check cx19 t19 = true := by decide +kernel
private theorem v20 : check cx20 t20 = true := Bool.and_eq_true_iff.mpr ⟨v18,v19⟩
private theorem v21 : check cx21 t21 = true := Bool.and_eq_true_iff.mpr ⟨v17,v20⟩
private theorem v22 : check cx22 t22 = true := by decide +kernel
private theorem v23 : check cx23 t23 = true := by decide +kernel
private theorem v24 : check cx24 t24 = true := Bool.and_eq_true_iff.mpr ⟨v22,v23⟩
private theorem v25 : check cx25 t25 = true := Bool.and_eq_true_iff.mpr ⟨v21,v24⟩
private theorem v26 : check cx26 t26 = true := Bool.and_eq_true_iff.mpr ⟨v14,v25⟩
private theorem v27 : check cx27 t27 = true := Bool.and_eq_true_iff.mpr ⟨v13,v26⟩
private theorem v28 : check cx28 t28 = true := Bool.and_eq_true_iff.mpr ⟨v8,v27⟩
private theorem v29 : check cx29 t29 = true := by decide +kernel
private theorem v30 : check cx30 t30 = true := by decide +kernel
private theorem v31 : check cx31 t31 = true := Bool.and_eq_true_iff.mpr ⟨v29,v30⟩
private theorem v32 : check cx32 t32 = true := by decide +kernel
private theorem v33 : check cx33 t33 = true := by decide +kernel
private theorem v34 : check cx34 t34 = true := Bool.and_eq_true_iff.mpr ⟨v32,v33⟩
private theorem v35 : check cx35 t35 = true := by decide +kernel
private theorem v36 : check cx36 t36 = true := by decide +kernel
private theorem v37 : check cx37 t37 = true := by decide +kernel
private theorem v38 : check cx38 t38 = true := Bool.and_eq_true_iff.mpr ⟨v36,v37⟩
private theorem v39 : check cx39 t39 = true := Bool.and_eq_true_iff.mpr ⟨v35,v38⟩
private theorem v40 : check cx40 t40 = true := Bool.and_eq_true_iff.mpr ⟨v34,v39⟩
private theorem v41 : check cx41 t41 = true := Bool.and_eq_true_iff.mpr ⟨v31,v40⟩
private theorem v42 : check cx42 t42 = true := by decide +kernel
private theorem v43 : check cx43 t43 = true := by decide +kernel
private theorem v44 : check cx44 t44 = true := Bool.and_eq_true_iff.mpr ⟨v42,v43⟩
private theorem v45 : check cx45 t45 = true := by decide +kernel
private theorem v46 : check cx46 t46 = true := Bool.and_eq_true_iff.mpr ⟨v44,v45⟩
private theorem v47 : check cx47 t47 = true := by decide +kernel
private theorem v48 : check cx48 t48 = true := by decide +kernel
private theorem v49 : check cx49 t49 = true := by decide +kernel
private theorem v50 : check cx50 t50 = true := Bool.and_eq_true_iff.mpr ⟨v48,v49⟩
private theorem v51 : check cx51 t51 = true := Bool.and_eq_true_iff.mpr ⟨v47,v50⟩
private theorem v52 : check cx52 t52 = true := Bool.and_eq_true_iff.mpr ⟨v46,v51⟩
private theorem v53 : check cx53 t53 = true := by decide +kernel
private theorem v54 : check cx54 t54 = true := by decide +kernel
private theorem v55 : check cx55 t55 = true := by decide +kernel
private theorem v56 : check cx56 t56 = true := Bool.and_eq_true_iff.mpr ⟨v54,v55⟩
private theorem v57 : check cx57 t57 = true := Bool.and_eq_true_iff.mpr ⟨v53,v56⟩
private theorem v58 : check cx58 t58 = true := Bool.and_eq_true_iff.mpr ⟨v52,v57⟩
private theorem v59 : check cx59 t59 = true := Bool.and_eq_true_iff.mpr ⟨v41,v58⟩
private theorem v60 : check cx60 t60 = true := Bool.and_eq_true_iff.mpr ⟨v28,v59⟩
theorem reject (x : List Int) (h : Holds (stage .c14).model.input x) : False := sound t60 v60 h
end Case14

end FleetHelpers.ElevenBroadCases
