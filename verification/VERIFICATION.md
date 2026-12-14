# Verifikationsprotokoll

## Ergebnis

Die drei öffentlichen Hauptsätze sind implementiert und geprüft:

- `BrackenMelloy.theorem_1_1`
- `BrackenMelloy.theorem_1_2`
- `BrackenMelloy.corollary_1_3`

Alle 57 Module unter `BrackenMelloy/` (9.010 Quellzeilen einschließlich
Kommentaren und Leerzeilen) werden transitiv von `BrackenMelloy.Main` importiert.
Der öffentliche Root-Import ist `import BrackenMelloy`.

## Geprüfte Versionen

- Lean `4.37.0-rc2`, Compilercommit `97c12b4b3a30da846df0acb6ea9bedffa21428ea`.
- mathlib `d13cbaa0e93b11069dfc3646e04aa9e004ab2e54`.
- Der mathlib-Checkout hatte keine Änderungen an versionierten Dateien.
- Die vollständigen Abhängigkeiten stehen in `lake-manifest.json`.

## Tatsächlich ausgeführte Prüfung

```bash
./scripts/lakew build
./scripts/lakew env lean Audit.lean
```

Beide Befehle endeten mit Status 0. Der abschließende Gesamtbuild meldete
`Build completed successfully (8003 jobs).` ohne Warnungen.
Diese Zahl umfasst die Lake-Abhängigkeitsziele; sie ist keine Zahl eigener
Projektmodule. Die protokollierte Ausgabe liegt in [build.log](build.log).

`Audit.lean` prüft die erwartete Axiomenliste der drei Hauptsätze mit
`#guard_msgs`. Eine zusätzliche Axiomabhängigkeit, insbesondere `sorryAx`,
würde diese Prüfung fehlschlagen lassen. Alle 13 ausgegebenen Prüfungen nennen
ausschließlich `propext`, `Classical.choice` und `Quot.sound`.
Die vollständige Ausgabe liegt in [axioms.txt](axioms.txt).

Im mathematischen Projektcode gibt es keine `sorry`-/`admit`-Beweise und keine
zusätzlich deklarierten Axiome. Die Quellen verwenden keine eigenen
`unsafe`-, `extern`- oder `implemented_by`-Umgehungen.

## Semantisch geprüfte Verbindungen

1. Der definierte Operator stimmt mit der wörtlichen Sinuskernformel auf
   der ursprünglichen dichten Domäne überein; seine beschränkte Fortsetzung
   ist eindeutig. Die Kernformel gilt anschließend für alle Elemente von `H`.
2. Der Hilbertraum ist das vollständige komplexe `L²` der positiven Halbgeraden.
   Die logarithmischen Koordinaten bilden eine tatsächliche unitäre Äquivalenz.
3. Die Fourierfrequenzkonvention, das Vorzeichen, die Faktoren von π und die
   Jacobifaktoren sind durch die Kernidentifikation abgesichert.
4. Der positive Teil ist die spezialisierte unveränderte mathlib-Definition
   des stetigen Funktionalkalküls. Die Tail-Abschätzung ist eine echte
   Operatorordnungsschranke für den ursprünglichen Operator.
5. Das wesentliche Spektrum verwendet die Konvention des Papers: Entfernen
   isolierter Eigenwerte endlicher komplexer Multiplizität.
6. Die Auswertung bei null betrifft den eindeutig bewiesenen ganzen
   Repräsentanten der Eigenfunktion. Die abschließenden Einfachheitssätze
   enthalten keine vorausgesetzte Analytizität oder Cauchyabschätzung.
7. Die kanonische Eigenfunktion hat Norm eins und positiv reellen Wert bei
   null; ihr ganzer Repräsentant ist auf der reellen Achse reell. Alle und nur
   die komplexen Phasenvielfachen sind normierte Maximierer.

## Umfang

Die Hauptresultate sind vollständig bewiesen. Mehrere Zwischenargumente des
Papers wurden durch andere bewiesene Argumente ersetzt; die genaue Zuordnung
und die Beweisvarianten stehen in [FORMALIZATION.md](FORMALIZATION.md). Das Projekt enthält keinen
numerischen Algorithmus zur Berechnung des Maximierers. `maximalEigenfunction`
wird aus dem bewiesenen eindeutigen Existenzsatz gewählt.

Zur erneuten Prüfung nach Änderungen genügt `./scripts/verify.sh`.
