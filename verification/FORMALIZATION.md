# Der Bracken–Melloy-Operator in Lean 4

Dieses Projekt formalisiert die Hauptresultate des Papers **Niklas Fraccaro,
*The Bracken–Melloy Operator: Essential Spectrum, Existence and Simplicity***.
Der Operator wird konkret auf

\[
H=L^2((0,\infty),dp;\mathbb C),\qquad
K(p,q)=-\frac{\sin(p^2-q^2)}{\pi(p-q)}
\]

konstruiert. Die stetig ergänzte Diagonale ist \(K(p,p)=-2p/\pi\).
Die Kernformel, Beschränktheit, Spektralaussagen und Eigenschaften der
Eigenfunktionen sind miteinander verbunden; die analytischen Eigenschaften
des konkreten Operators werden in den abschließenden Sätzen nicht als
zusätzliche Voraussetzungen angenommen.

<!-- BUILD_STATUS_START -->
**Prüfstatus:** Der Gesamtbuild einschließlich
[BrackenMelloy/Main.lean](../BrackenMelloy/Main.lean) und des öffentlichen
Bibliothekseinstiegs ist **erfolgreich und ohne Warnungen** abgeschlossen:
**8003 Build-Jobs**. Alle **57 Projektmodule** werden transitiv vom öffentlichen
Einstieg erreicht. [Audit.lean](../Audit.lean) ist ebenfalls erfolgreich:
Die drei automatisch abgeglichenen Hauptsätze und alle 13 ausgegebenen
Axiomprüfungen nennen ausschließlich `propext`, `Classical.choice` und
`Quot.sound`. [scripts/verify.sh](../scripts/verify.sh) reproduziert Gesamtbuild
und Audit.
<!-- BUILD_STATUS_END -->

## Reproduzierbarer Build

Die Versionen sind im Projekt fixiert:

| Bestandteil | Festgelegte Version | Datei |
| --- | --- | --- |
| Lean | `leanprover/lean4:v4.37.0-rc2` | [lean-toolchain](../lean-toolchain) |
| mathlib | [`d13cbaa0e93b11069dfc3646e04aa9e004ab2e54`](https://github.com/leanprover-community/mathlib4/tree/d13cbaa0e93b11069dfc3646e04aa9e004ab2e54) | [lakefile.toml](../lakefile.toml) |
| Transitive Abhängigkeiten | Festgeschriebene Git-Revisionen | [lake-manifest.json](../lake-manifest.json) |
| Lean-Bibliothek | `BrackenMelloy` | [lakefile.toml](../lakefile.toml) |

Mit installiertem [elan](https://github.com/leanprover/elan) und Git im Projektverzeichnis:

```bash
lake exe cache get
lake build
lake env lean Audit.lean
```

`lean-toolchain` wählt die erforderliche Lean-Version. Lake bezieht fehlende
Abhängigkeiten anhand der mitgelieferten `lake-manifest.json` automatisch.
`lake exe cache get` lädt passende mathlib-Artefakte und vermeidet einen
vollständigen Neubau von mathlib. Der erste Lauf benötigt Netzwerkzugriff.
Für die Reproduktion bleiben `lean-toolchain`, `lakefile.toml` und
`lake-manifest.json` unverändert; `lake update` ist hierfür nicht erforderlich.

Unter Bash fasst der folgende Aufruf die letzten beiden Prüfschritte zusammen:

```bash
./scripts/verify.sh
```

Der öffentliche Einstieg lautet:

```lean
import BrackenMelloy.Main

#check BrackenMelloy.theorem_1_1
#check BrackenMelloy.theorem_1_2
#check BrackenMelloy.corollary_1_3
```

Auch `import BrackenMelloy` exportiert diese Schnittstelle. Einzelne
Beweisteile lassen sich gezielt bauen:

```bash
lake build BrackenMelloy.Operator.ExtensionUniqueness
lake build BrackenMelloy.Operator.KernelClosure
lake build BrackenMelloy.Spectral.Backflow
lake build BrackenMelloy.Operator.CanonicalEigenfunction
```

[scripts/lakew](../scripts/lakew) ist ein optionaler Wrapper für die vorbereitete
Arbeitsumgebung. Er akzeptiert dieselben Argumente, beispielsweise
`./scripts/lakew build BrackenMelloy.Operator.ExtensionUniqueness`.
Für eine reguläre elan-Installation genügen die normalen `lake`-Befehle.

## Zuordnung zum Paper

Die folgenden Namen befinden sich im Namespace `BrackenMelloy`, sofern kein
weiterer Namespace angegeben ist. Die öffentliche Schnittstelle in
[BrackenMelloy/Main.lean](../BrackenMelloy/Main.lean) enthält die folgenden Sammelsätze.

| Paper | Öffentlicher Sammelsatz | Inhalt |
| --- | --- | --- |
| Theorem 1.1 | `theorem_1_1` | Eindeutige beschränkte selbstadjungierte Fortsetzung, Ordnungsschranken, wesentliches Spektrum, kompakter positiver Teil, positives diskretes Spektralmaximum |
| Theorem 1.2 | `theorem_1_2` | Eindeutige ganze Repräsentanten bei \(c\ne0\), Nichtverschwinden bei null und Einfachheit positiver Eigenwerte |
| Corollary 1.3 | `corollary_1_3` | Eindeutige kanonische Normierung, Reellwertigkeit und Charakterisierung aller normierten Maximierer durch eine Phase |

`maximalEigenfunction` bezeichnet den kanonisch gewählten Vektor.
`maximalEigenfunction_spec`, `maximalEigenfunction_entire`,
`maximalEigenfunction_origin_positive`, `maximalEigenfunction_real` und
`unit_maximizers_iff_phase` stellen seine Eigenschaften einzeln zur Verfügung.
Die folgenden Tabellen ordnen die zugrunde liegenden Deklarationen den
einzelnen Behauptungen zu.

### Theorem 1.1: Fortsetzung, wesentliches Spektrum und Existenz

| Aussage | Vorhandene Deklaration | Modul |
| --- | --- | --- |
| Eindeutige beschränkte Fortsetzung der ursprünglichen Sinuskernformel auf \(C_c^\infty(0,\infty)\) | `existsUnique_bounded_sineKernel_extension` | [ExtensionUniqueness](../BrackenMelloy/Operator/ExtensionUniqueness.lean) |
| Kernformel für jedes \(L^2\)-Argument | `backflowOperator_isKernelOperator` | [KernelClosure](../BrackenMelloy/Operator/KernelClosure.lean) |
| Selbstadjungiertheit und \(-I\le B\le I\) | `backflowOperator_isSelfAdjoint`, `neg_one_le_backflowOperator`, `backflowOperator_le_one` | [Definition](../BrackenMelloy/Operator/Definition.lean) |
| Kompaktheit von \(B^+\) | `isCompactOperator_backflowOperator_posPart` | [Backflow](../BrackenMelloy/Spectral/Backflow.lean) |
| \(\sigma_{\mathrm{ess}}(B)=[-1,0]\) | `essentialSpectrum_backflowOperator` | [Backflow](../BrackenMelloy/Spectral/Backflow.lean) |
| \(c_{\mathrm{BM}}=\sup\sigma(B)>0\), isolierter Eigenwert endlicher Vielfachheit | `brackenMelloyConstant_pos_and_discrete` | [Backflow](../BrackenMelloy/Spectral/Backflow.lean) |
| Nichttrivialer Eigenvektor beim Spektralmaximum | `exists_backflow_maximal_eigenvector` | [Backflow](../BrackenMelloy/Spectral/Backflow.lean) |

`brackenMelloyConstant` ist als `sSup (spectrum ℝ backflowOperator)` definiert.
`Spectral.essentialSpectrum` folgt genau der Konvention des Papers: Vom
reellen Spektrum werden die isolierten Eigenwerte endlicher komplexer
Vielfachheit entfernt. `Spectral.IsDiscreteSpectralValue` enthält ausdrücklich
Spektralzugehörigkeit, einen positiven Isolationsradius, Eigenwerteigenschaft
und Endlichdimensionalität des Eigenraums. Für den selbstadjungierten Operator
entspricht das reelle Spektrum dem komplexen Spektrum auf der reellen Achse.

### Theorem 1.2: Ganze Repräsentanten und Einfachheit

Die allgemeinen Sätze für einen Operator mit der tatsächlichen Kernformel
werden mit `backflowOperator_isKernelOperator` auf den konkreten Operator angewandt.

| Aussage | Vorhandene Deklaration | Modul |
| --- | --- | --- |
| Eindeutiger ganzer Repräsentant jedes Eigenvektors zu \(c\ne0\) | `IsKernelOperator.existsUnique_entire_eigenfunction` | [KernelRealization](../BrackenMelloy/Operator/KernelRealization.lean) |
| Ein nichttrivialer Eigenvektor verschwindet am Ursprung nicht | `IsKernelOperator.eigenfunction_origin_ne_zero` | [Simplicity](../BrackenMelloy/Operator/Simplicity.lean) |
| Injektivität der Auswertung bei null | `IsKernelOperator.eigenspaceEvaluation_injective` | [Simplicity](../BrackenMelloy/Operator/Simplicity.lean) |
| Komplexe Eigenraumdimension eins | `IsKernelOperator.finrank_eigenspace_eq_one` | [Simplicity](../BrackenMelloy/Operator/Simplicity.lean) |

Der Ausdruck \(f(0)\) bezeichnet hierbei den Wert des **eindeutigen ganzen
Repräsentanten**. Die beliebige punktweise Repräsentation einer \(L^2\)-Klasse
wird dafür nicht verwendet. Einige interne Sätze haben die stärkere
Voraussetzung `c ≠ 0` anstelle der im Paper für die Einfachheitsaussage
benutzten Positivität.

### Corollary 1.3: Eindeutiger normierter Maximierer

| Aussage | Vorhandene Deklaration | Modul |
| --- | --- | --- |
| Eindeutige Normierung mit \(\|f_*\|=1\) und positiv reellem \(f_*(0)\) | `IsKernelOperator.existsUnique_canonicalEigenfunction` | [CanonicalEigenfunction](../BrackenMelloy/Operator/CanonicalEigenfunction.lean) |
| Reellwertigkeit des ganzen Repräsentanten auf der reellen Achse | `IsKernelOperator.canonicalEigenfunction_real` | [CanonicalEigenfunction](../BrackenMelloy/Operator/CanonicalEigenfunction.lean) |
| Jeder normierte Maximierer unterscheidet sich um \(e^{i\theta}\) | `IsKernelOperator.spectral_maximizer_eq_phase` | [Rayleigh](../BrackenMelloy/Operator/Rayleigh.lean) |

Die Existenzvoraussetzung des allgemeinen Normierungssatzes wird durch
`brackenMelloyConstant_hasEigenvalue` erfüllt. Die Rayleigh-Schranke wird aus
dem tatsächlichen Spektralsupremum hergeleitet.

## Mathematisches Modell und Fourierkonvention

`H` ist `Lp ℂ 2 halfLineMeasure` mit
`halfLineMeasure = volume.restrict (Ioi 0)`. `LogH` ist das komplexe
\(L^2(\mathbb R)\). Das Skalarprodukt ist wie im Paper antilinear im ersten
Argument. Die explizit konstruierte unitäre Äquivalenz lautet

\[
(Lf)(x)=e^{x/2}f(e^x),\qquad
(L^{-1}g)(p)=e^{-\log(p)/2}g(\log p)\quad(p>0).
\]

mathlib verwendet

\[
\mathcal Ff(t)=\int_{\mathbb R}e^{-2\pi ixt}f(x)\,dx,
\]

während das Paper die normierte Frequenzvariable \(\xi\) mit Exponent
\(-i\xi x\) benutzt. Es gilt
\(\mathcal Ff(t)=\sqrt{2\pi}\,\widehat f_{\rm Paper}(2\pi t)\).
Der konstante Faktor hebt sich bei der Konjugation eines Multiplikators auf.
Deshalb sind im Code

\[
a(t)=\frac1{1+e^{-4\pi^2t}},\quad b=1-a,\quad
(Vg)(x)=e^{i e^{2x}}g(x),
\]

und

\[
A=V(\mathcal F^{-1}M_a\mathcal F)V^*
  +V^*(\mathcal F^{-1}M_b\mathcal F)V-I,\qquad B=L^{-1}AL.
\]

Im Code heißen die beiden Fouriermultiplikatoren `aFourier` und `bFourier`;
ein unbeschränkter Differentiationsoperator wird nicht benötigt.

Die ursprüngliche positive Testdomäne ist explizit modelliert durch glatte
Funktionen auf \(\mathbb R\) mit kompaktem Träger innerhalb von \((0,\infty)\).
`denseRange_positiveCompactSmoothToH` beweist ihre Dichte in `H`.

## Bewusst angepasste Beweise

Die Resultate werden mit vollständigen Lean-Beweisen verbunden. Mehrere
Beweiswege wurden gegenüber dem Paper geändert, um vorhandene mathlib-Sätze
direkt einzusetzen und zusätzliche Infrastruktur zu vermeiden.

1. **Kernidentifikation durch eine integrable Ableitung.**
   [LogisticFourier](../BrackenMelloy/Operator/LogisticFourier.lean) berechnet die
   Fouriertransformierte von \(a'\) aus Beta-Integral und Gamma-Reflexion:
   \(\mathcal F(a')(s)=s/(2\sinh(s/2))\) für \(s\ne0\).
   Partielle Integration und ein analytischer dividierter Phasendifferenzenquotient
   ergeben die Kernformel auf glatten kompakten Tests. Die verschwindende
   Phasendifferenz entfernt die Singularität vor der Integration. Hierfür
   werden gewöhnliche Bochner-Integrale verwendet. Anschließend schließen
   lokale kompakte Kernoperatoren und Dichte die Formel auf alle \(L^2\)-Argumente.

2. **Lokalisierung durch eine Operatorfaktorisierung.**
   Der Konturshift wird für die konkreten regularisierten Symbole bewiesen.
   Die resultierende Fourieridentität faktorisiert das gemischte Produkt
   durch zwei beschränkte Fouriermultiplikatoren und einen beschränkten
   Multiplikationsoperator. Ein starker Grenzübergang entfernt die
   Regularisierung. [TailCross](../BrackenMelloy/Localization/TailCross.lean)
   liefert die Kreuzschranke; [HardTail](../BrackenMelloy/Localization/HardTail.lean)
   macht daraus die benötigte Schranke außerhalb großer Intervalle.
   Der Hilbert-Schmidt-Nachweis bleibt für die lokale Kompaktheit erhalten.

3. **Intervall im Spektrum durch Frequenzpakete und die Kreuzschranke.**
   [MultiplierPackets](../BrackenMelloy/Spectral/MultiplierPackets.lean) und
   [IntervalSpectrum](../BrackenMelloy/Spectral/IntervalSpectrum.lean) konstruieren
   für jedes \(\varepsilon>0\) normierte approximative Eigenvektoren zu
   \(a(\xi)-1\). Translation und die Kreuzschranke kontrollieren den zweiten
   positiven Summanden. Daraus folgt \([-1,0]\subseteq\sigma(B)\).
   Jeder Punkt dieses Intervalls ist im Spektrum nicht isoliert; zusammen mit
   der Diskretheit aller positiven Spektralwerte ergibt dies das wesentliche
   Spektrum in der Konvention des Papers. Ein allgemeines Weyl-Kriterium
   oder die schwache Konvergenz einer Singularfolge wird dafür nicht benötigt.

4. **Kompaktheit des positiven Teils durch stetigen Funktionalkalkül.**
   [PositivePart](../BrackenMelloy/Spectral/PositivePart.lean) zeigt zunächst,
   dass der stetige Funktionalkalkül kompakte Differenzen selbstadjungierter
   Operatoren erhält. Die lokalisierten Operatoren haben positive Teile mit
   Norm gegen null. Damit ist \(B^+\) ein Normgrenzwert kompakter Operatoren.
   Die Isoliertheit positiver Spektralwerte wird anschließend auf die
   Spektraltheorie kompakter selbstadjungierter Operatoren zurückgeführt.
   Die Calkin-Algebra wird nicht als zusätzliche Bibliothek eingeführt.

5. **Ein expliziter positiver Testvektor.**
   Anstelle des kleinen Skalierungsparameters aus §3.3 wird
   \(v(p)=(3-10p)1_{(0,1/2]}(p)\) verwendet. Die bewiesenen exakten Schranken sind
   \[
   \|v\|^2=\frac76,\qquad
   \pi\,\operatorname{Re}\langle v,Bv\rangle\ge\frac7{768}>0.
   \]
   Sie stehen in [PositiveTrial](../BrackenMelloy/PositiveTrial.lean) und
   [PositiveWitness](../BrackenMelloy/Operator/PositiveWitness.lean).
   Das liefert die erforderliche Positivität ohne numerische Spektralrechnung.

6. **Komplexanalytischer Schluss mit gewichtetem Maximumprinzip.**
   Die Cauchytransformierten werden durch einen gemeinsam integrierten,
   regulären Ausdruck fortgesetzt. Für die Wronskian-Funktion wird die
   Wachstumsabschätzung mit dem Polynomgewicht \((R^2-z^2)^2\) kombiniert.
   Maximumprinzip und Liouville ersetzen den Schritt mit gebrochenen Potenzen
   und Kreis-Mittelwerten aus §4.4. Danach liefert die injektive Auswertung
   bei null die Eindimensionalität des Eigenraums.

## Prüfung der Beweise

Die Dateien verwenden gewöhnliche Lean-Beweisterme.
[Audit.lean](../Audit.lean) prüft die drei Sammelsätze mit `#guard_msgs` auf die
exakte erwartete Axiomliste

```text
[propext, Classical.choice, Quot.sound]
```

Eine zusätzliche Abhängigkeit, insbesondere `sorryAx`, lässt diese Prüfung
fehlschlagen. Weitere `#print axioms`-Aufrufe zeigen die Abhängigkeiten zentraler
Zwischensätze an. Die drei abgeglichenen Prüfungen und sämtliche 13 zusätzlichen
Prüfausgaben wurden erfolgreich ausgeführt. Gesamtbuild und Audit sind mit
`./scripts/verify.sh` reproduzierbar; der Audit allein läuft mit
`lake env lean Audit.lean`.

Für eigene Prüfungen genügt beispielsweise:

```lean
import BrackenMelloy

#print axioms BrackenMelloy.theorem_1_1
#print axioms BrackenMelloy.theorem_1_2
#print axioms BrackenMelloy.corollary_1_3
#print axioms BrackenMelloy.existsUnique_bounded_sineKernel_extension
#print axioms BrackenMelloy.backflowOperator_isKernelOperator
#print axioms BrackenMelloy.essentialSpectrum_backflowOperator
```

`propext`, `Classical.choice` und `Quot.sound` sind die üblichen logischen
Grundlagen der hier benutzten Lean/mathlib-Beweise. Die Hauptsätze haben keine
zusätzlichen mathematischen Hypothesen über einen noch zu konstruierenden
Operator, eine unbewiesene Kernformel oder eine vorausgesetzte Tail-Schätzung.

## Herkunft und Lizenzen

Die eigenen Projektteile stehen unter [Apache License 2.0](../LICENSE).
Die Copyright- und Herkunftsangaben übernommener Dateien bleiben erhalten.

- **mathlib:** [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4),
  fixierter Commit oben; unter anderem L²-Fouriertransformation, Maßtheorie,
  komplexe Analysis, kompakte Operatoren und stetiger Funktionalkalkül.
- **Spectra / Adam Bornemann:** Drei gezielt portierte Dateien aus
  [`adambornemann-glitch/Spectra`, Commit `8dbaaf6728d1342ae16acf79fd7eef7c59b37e63`](https://github.com/adambornemann-glitch/Spectra/tree/8dbaaf6728d1342ae16acf79fd7eef7c59b37e63):
  `IntegralOperator.lean`, `RectangleSimple.lean`, `IntegralOperatorCompact.lean`
  unter [BrackenMelloy/Analysis](../BrackenMelloy/Analysis).
  Sie liefern kompakte Integraloperatoren aus L²-Kernen und die dafür benutzte
  Dichte rechteckiger einfacher Funktionen. Apache-2.0-Lizenz:
  [third_party/Spectra-LICENSE](../third_party/Spectra-LICENSE).
- **ATLAS / Meta Platforms, Inc. and affiliates:** Der Satz über endlich viele
  Eigenwerte eines kompakten selbstadjungierten Operators außerhalb jeder
  Umgebung von null stammt aus
  [`facebookresearch/atlas-lean`, Commit `5d2bbea27beea4c52237341f01ad734ae807f723`](https://github.com/facebookresearch/atlas-lean/blob/5d2bbea27beea4c52237341f01ad734ae807f723/MathlibExt/Analysis/InnerProductSpace/CompactSelfAdjointFiniteEigenvalues.lean).
  Die übernommene Datei ist
  [CompactEigenvalues.lean](../BrackenMelloy/Spectral/CompactEigenvalues.lean).
  Der vollständige Originaltext der Lizenz steht daneben in
  [ATLAS_LICENSE.txt](../BrackenMelloy/Spectral/ATLAS_LICENSE.txt): Apache 2.0 mit
  einem vorangestellten Hinweis zur nicht beabsichtigten Nutzung der Codebasis
  für Entwicklung oder Evaluation von ML-Modellen. Dieser Hinweis wurde
  unverändert erhalten; die Projektlizenz ersetzt die Quelldokumente nicht.

Es werden gezielt diese dokumentierten Quellen verwendet. Ein Build dieses
Projekts bestätigt die hier eingebundenen und angepassten Module; daraus
folgt keine Aussage über den Buildzustand der vollständigen Ursprungsprojekte.
