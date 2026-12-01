# Вывод и население типов Хиндли–Милнера в miniKanren

Полный исходный текст статьи «Вывод и население типов Хиндли–Милнера
в miniKanren с локальным обобщением».
Редакция от 1 декабря 2026 г.

## Состав комплекта

- `article.tex` — преамбула, название, аннотация и подключение разделов.
- `sections/*.tex` — полный основной текст, доказательства, схема и приложение.
- `references.bib` — библиография.
- `Makefile` — сборка XeLaTeX и BibTeX.
- `SOURCES.md` — версия формального артефакта и сведения об источниках.

Внешние изображения не требуются: схема зависимостей строится TikZ.
Поле автора оставлено пустым; имена и аффилиации можно указать в `\author{}`.

## Сборка

Требуются XeLaTeX, BibTeX и русские переносы. Используются пакеты
`fontspec`, `polyglossia`, `amsmath`, `amssymb`, `amsthm`, `mathtools`,
`geometry`, `microtype`, `booktabs`, `tabularx`, `longtable`, `array`,
`enumitem`, `graphicx`, `tikz`, `needspace`, `natbib`, `xurl`, `hyperref`,
`bookmark`, `fancyhdr`, `caption`; шрифты Liberation Serif, Liberation Sans
и DejaVu Sans Mono.

Обычный набор зависимостей для Debian/Ubuntu:

```sh
sudo apt install texlive-xetex texlive-latex-extra texlive-lang-cyrillic fonts-liberation fonts-dejavu-core
```

В каталоге исходников выполните:

```sh
make
```

Либо соберите вручную:

```sh
xelatex -interaction=nonstopmode -halt-on-error article.tex
bibtex article
xelatex -interaction=nonstopmode -halt-on-error article.tex
xelatex -interaction=nonstopmode -halt-on-error article.tex
```

Результат — `article.pdf`. При изменении шрифтов или конфигурации переносов
возможно другое разбиение на страницы. Для сборки не нужен доступ к интернету
или локальная копия программного артефакта.

## Редакция

Текст изложен от лица авторов исследования. Основной вопрос — реализация
вывода и населения типов Хиндли–Милнера в чистом miniKanren. FOHH и локальное
обобщение вводятся как средство решения этой задачи; границы расширения
языка указаны явно. Название hhKanren используется для программного и
доказательного артефакта. В разделе связанных
работ сохранены конкретные сопоставления методов и ограничения утверждений
о приоритете. Литературные и математические предпосылки не заменены
безусловными заявлениями о новизне или завершении поиска.

Из корня репозитория статью можно собрать командой `make -C article`,
а путеводитель Rocq — независимо, командой `make -C verification docs`.
CI собирает статью и документацию в отдельных заданиях, объединяет готовые
результаты только при подготовке сайта и публикует
[PDF на GitHub Pages](https://progminer.github.io/hhKanren/hm_inference_inhabitation.pdf)
рядом с документацией формализации.
